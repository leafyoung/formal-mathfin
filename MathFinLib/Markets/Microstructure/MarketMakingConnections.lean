/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.Microstructure.MatrixMarketMakingRiccati
public import MathFinLib.Pricing.CovarianceMarket

/-!
# From market covariance to single-asset inventory quotes

For a one-asset market with constant covariance rate `C₀` under a pricing measure, the variance of
its deflated price gain over `[0, T]` is `C₀[0,0] T`. In numéraire units this gives the covariance
input to the one-asset market-making approximation. With `d = z (α₂ᵇ + α₂ᵃ) > 0` the Hermitian
scale has sole entry `√(γ d C₀[0,0])`; the `(0, 0)` entry `A` of the matrix value coefficient
solves `A' = 2 d A² − γ C₀[0,0] / 2`. The bid and ask reservation levels are the inventory steps of
the resulting quadratic ansatz: `(θ(t,q) − θ(t,q ± z)) / z`.

The HJ identity below is conditional on the remaining two scalar coefficient equations. The quote
result is exact for the exponential-intensity objectives **at the reservation levels of the
quadratic ansatz**, not an optimal-control verification or an approximation error bound. The
risk-neutral quote objective can still be used with a positive inventory risk penalty `γ`.

## Main results

* `Market.HasCovarianceRate.variance_deflated_gain_fin_one`: normalized terminal gain variance
  identifies the covariance rate when `T > 0`.
* `Market.HasCovarianceRate.hasDerivAt_mmMatrixValueCoeff_fin_one`: the matrix Riccati yields the
  scalar coefficient ODE at the market's covariance rate.
* `Market.HasCovarianceRate.valueFunction_satisfies_approxHJ_fin_one`: the same coefficient gives
  the approximate HJ identity written in terms of inventory differences.
* `mmSkew_fin_one`: the closed-form inventory skew of the quotes from the matrix coefficient.
* `Market.HasCovarianceRate.objective_lt_at_mmQuote_fin_one`: variance-calibrated quotes uniquely
  maximize the CARA or risk-neutral fill objective at the corresponding inventory difference.

## References

* [Bergault et al., *Closed-form approximations in multi-asset market
  making*][BergaultEtAlMarketMaking], Propositions 1 and 2, §3.3.3.

## Tags

market making, inventory risk, covariance rate, Riccati equation, optimal quotes, MSC 91G80,
MSC 49L20, JEL G14
-/

@[expose] public section

namespace MathFinLib

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.Operator

/-- For one asset the matrix coefficient has sole entry `a(t)/(2d)`, where `a(t)` is the
scalar Riccati closed form at the sole entry of the Hermitian scale. -/
theorem mmMatrixValueCoeff_fin_one_eq {d : ℝ} (hd : 0 < d)
    {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.IsHermitian) (T t : ℝ) :
    mmMatrixValueCoeff (fun _ ↦ d) hG T t 0 0 = riccatiCoeff (G 0 0) T t / (2 * d) := by
  let U : Matrix (Fin 1) (Fin 1) ℝ := hG.eigenvectorUnitary
  have hUmul : U * star U = 1 := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.prop
  have hU : U 0 0 * (star U) 0 0 = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hUmul
  have hdiag (v : Fin 1 → ℝ) : (U * diagonal v * star U) 0 0 = v 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq]
    rw [show U 0 0 * v 0 * (star U) 0 0 = v 0 * (U 0 0 * (star U) 0 0) by ring, hU, mul_one]
  have hG00 : G 0 0 = hG.eigenvalues 0 := by
    have hSpec : G = U * diagonal hG.eigenvalues * star U := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, RCLike.ofReal_real_eq_id,
        Function.comp_def, id_eq] using hG.spectral_theorem
    exact (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hSpec).trans (hdiag _)
  have ha : matrixRiccatiCoeff hG T t 0 0 = riccatiCoeff (G 0 0) T t := by
    rw [matrixRiccatiCoeff_eq, hG00]
    exact hdiag _
  simp only [mmMatrixValueCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.diagonal_apply_eq, ha]
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  calc
    _ = riccatiCoeff (G 0 0) T t / (2 * (Real.sqrt d) ^ 2) := by field_simp [hs] <;> ring
    _ = _ := by rw [Real.sq_sqrt hd.le]

/-- With one asset, the half-difference of the matrix-coefficient quotes has inventory slope
`−a(t)/d`; the objective-specific quote constant cancels. -/
theorem mmSkew_fin_one {d : ℝ} (hd : 0 < d)
    {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.IsHermitian) (B : ℝ → ℝ) (T t z c q : ℝ) :
    let A := fun s ↦ mmMatrixValueCoeff (fun _ ↦ d) hG T s 0 0
    (mmQuoteAsk A B z c t q - mmQuoteBid A B z c t q) / 2 =
      -(riccatiCoeff (G 0 0) T t / d) * q - B t := by
  dsimp only
  rw [mmSkew_linear, mmMatrixValueCoeff_fin_one_eq hd]
  field_simp [hd.ne']

private theorem quadratic_inventoryDifference_div (A B C : ℝ → ℝ) (t q z : ℝ)
    (hz : z ≠ 0) (bid : Bool) :
    let θ := fun x ↦ -A t * x ^ 2 - B t * x - C t
    let x := if bid then q + z else q - z
    (θ q - θ x) / z =
      if bid then mmQuoteBid A B z 0 t q else mmQuoteAsk A B z 0 t q := by
  cases bid <;> simp [mmQuoteBid, mmQuoteAsk, expIntensityQuote] <;> field_simp [hz] <;> ring

namespace Market.HasCovarianceRate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market (Fin 1) Ω} {T : ℝ≥0}
  {Q : Measure Ω} {C₀ : Matrix (Fin 1) (Fin 1) ℝ}

/-- The variance of the deflated price gain is the constant covariance rate times the horizon. -/
theorem variance_deflated_gain_fin_one (hCov : M.HasCovarianceRate T Q fun _ _ ↦ C₀)
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) :
    Var[fun ω ↦ M.deflated 0 T ω - M.deflated 0 0 ω; Q] = C₀ 0 0 * (T : ℝ) := by
  let := hQ.isProb
  have h0 : 0 ≤ C₀ 0 0 := (hCov.posSemidef hT).diag_nonneg
  have hg : HasLaw (fun ω ↦ M.deflated 0 T ω - M.deflated 0 0 ω)
      (gaussianReal 0 (C₀ 0 0 * (T : ℝ)).toNNReal) Q := by
    simpa only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, one_mul, mul_one] using
      hCov.hasLaw_gain hQ (fun _ ↦ 1)
  rw [hg.variance_eq, variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (mul_nonneg h0 T.2)

/-- Projecting the matrix market-making Riccati to its sole entry gives `A' = 2d A² − γ C₀[0,0]/2`.
The covariance rate supplies the nonnegative `C₀[0,0]`, so the Hermitian scale is constructed here
rather than assumed. -/
theorem hasDerivAt_mmMatrixValueCoeff_fin_one (hCov : M.HasCovarianceRate T Q fun _ _ ↦ C₀)
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) {d γ : ℝ} (hd : 0 < d) (hγ : 0 ≤ γ) (t : ℝ) :
    let g : Fin 1 → ℝ := fun _ ↦ Real.sqrt (γ * d * C₀ 0 0)
    let A := fun s ↦ mmMatrixValueCoeff (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ) s 0 0
    HasDerivAt A (2 * d * A t ^ 2 - γ * C₀ 0 0 / 2) t := by
  intro g A
  let := hQ.isProb
  have h0 : 0 ≤ C₀ 0 0 := (hCov.posSemidef hT).diag_nonneg
  let G := diagonal g
  let S : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ Real.sqrt d
  have hGsq : G * G = γ • (S * C₀ * S) := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [G, S, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq]
    change Real.sqrt (γ * d * C₀ 0 0) * Real.sqrt (γ * d * C₀ 0 0) =
      γ * (Real.sqrt d * C₀ 0 0 * Real.sqrt d)
    calc
      _ = γ * d * C₀ 0 0 := by rw [← pow_two, Real.sq_sqrt (mul_nonneg (mul_nonneg hγ hd.le) h0)]
      _ = γ * (Real.sqrt d) ^ 2 * C₀ 0 0 := by rw [Real.sq_sqrt hd.le]
      _ = _ := by ring
  have hmat := hasDerivAt_mmMatrixValueCoeff (fun _ : Fin 1 ↦ d) (fun _ ↦ hd) C₀ γ
    (isHermitian_diagonal g) hGsq (T : ℝ) t
  let entry := (Matrix.entryLinearMap ℝ ℝ (0 : Fin 1) (0 : Fin 1)).mkContinuous 1 fun N ↦ by
    change ‖N 0 0‖ ≤ 1 * ‖N‖
    rw [one_mul]
    exact Matrix.norm_apply_le_linfty_opNorm N 0 0
  have h := entry.hasFDerivAt.comp_hasDerivAt t hmat
  let At := mmMatrixValueCoeff (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ) t
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (At * diagonal (fun _ ↦ d) * At) - (γ / 2) • C₀
  change HasDerivAt A (D 0 0) t at h
  have hD : D 0 0 = 2 * d * (At 0 0) ^ 2 - γ * C₀ 0 0 / 2 := by
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq]
    ring
  exact h.congr_deriv hD

/-- The covariance-calibrated matrix coefficient gives the quadratic approximate HJ equation
in one asset. Each side's quadratic Hamiltonian is evaluated at the corresponding inventory
jump difference of the same ansatz `θ`. The `B` and `C` derivative equations remain hypotheses. -/
theorem valueFunction_satisfies_approxHJ_fin_one (hCov : M.HasCovarianceRate T Q fun _ _ ↦ C₀)
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) {γ z α₀b α₁b α₂b α₀a α₁a α₂a : ℝ}
    (hγ : 0 ≤ γ) (hz : 0 < z) (hd : 0 < z * (α₂b + α₂a)) (B C : ℝ → ℝ) (t q : ℝ) :
    let A := fun s ↦ mmMatrixValueCoeff (fun _ : Fin 1 ↦ z * (α₂b + α₂a))
      (isHermitian_diagonal (fun _ ↦ Real.sqrt (γ * (z * (α₂b + α₂a)) * C₀ 0 0))) (T : ℝ) s 0 0
    let θ := fun s x ↦ -(A s) * x ^ 2 - B s * x - C s
    HasDerivAt B (2 * z * (α₁b - α₁a) * A t + 2 * z ^ 2 * (α₂b - α₂a) * A t ^ 2
      + 2 * z * (α₂b + α₂a) * A t * B t) t →
    HasDerivAt C (z * (α₀b + α₀a) + z ^ 2 * (α₁b + α₁a) * A t + z * (α₁b - α₁a) * B t
      + z ^ 3 * (α₂b + α₂a) * A t ^ 2 / 2 + z * (α₂b + α₂a) * B t ^ 2 / 2
      + z ^ 2 * (α₂b - α₂a) * A t * B t) t →
    let pb := (θ t q - θ t (q + z)) / z
    let pa := (θ t q - θ t (q - z)) / z
    HasDerivAt (fun s ↦ θ s q)
      (γ * C₀ 0 0 / 2 * q ^ 2 - z * (α₀b + α₁b * pb + α₂b * pb ^ 2 / 2)
        - z * (α₀a + α₁a * pa + α₂a * pa ^ 2 / 2)) t := by
  intro A θ hB hC pb pa
  let := hQ.isProb
  have hσ : Real.sqrt (C₀ 0 0) ^ 2 = C₀ 0 0 := Real.sq_sqrt (hCov.posSemidef hT).diag_nonneg
  have hA' : HasDerivAt A (2 * (z * (α₂b + α₂a)) * A t ^ 2 - γ * C₀ 0 0 / 2) t :=
    hCov.hasDerivAt_mmMatrixValueCoeff_fin_one hQ hT hd hγ t
  have hA : HasDerivAt A (2 * z * (α₂b + α₂a) * A t ^ 2 - γ * Real.sqrt (C₀ 0 0) ^ 2 / 2) t := by
    rw [hσ, mul_assoc (2 : ℝ) z (α₂b + α₂a)]
    exact hA'
  have h := valueFunction_satisfies_approxHJ γ (Real.sqrt (C₀ 0 0)) z α₀b α₁b α₂b α₀a α₁a α₂a
    hz A B C t q hA hB hC
  rw [hσ] at h
  have hb : pb = 2 * A t * q + A t * z + B t := by
    simpa [pb, θ, mmQuoteBid, expIntensityQuote] using
      quadratic_inventoryDifference_div A B C t q z hz.ne' true
  have ha : pa = -2 * A t * q + A t * z - B t := by
    simpa [pa, θ, mmQuoteAsk, expIntensityQuote] using
      quadratic_inventoryDifference_div A B C t q z hz.ne' false
  rw [hb, ha]
  convert h using 1
  field_simp [hz.ne']
  ring

/-- At the signed inventory difference of the matrix-coefficient ansatz, the quote computed from
`Var[ΔS; Q] / T` strictly beats every other quote. Take `bid = true` for a purchase, `false` for
a sale, and `ξ = γ` for CARA or `ξ = 0` for the risk-neutral fill objective. `ΔS` is the deflated
price gain. The variance-based coefficient used in the quotes is the sole entry of the same
matrix coefficient used in `θ`; this follows from the gain law and the one-entry spectral form. -/
theorem objective_lt_at_mmQuote_fin_one (hCov : M.HasCovarianceRate T Q fun _ _ ↦ C₀)
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) {d γ z k ξ : ℝ} (hd : 0 < d)
    (hγ : 0 < γ) (hz : 0 < z) (hk : 0 < k) (hξ : ξ = 0 ∨ ξ = γ)
    (B C : ℝ → ℝ) (t q : ℝ) (bid : Bool) :
    let g : Fin 1 → ℝ := fun _ ↦ Real.sqrt (γ * d * C₀ 0 0)
    let A := fun s ↦ mmMatrixValueCoeff (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ) s 0 0
    let v := Var[fun ω ↦ M.deflated 0 T ω - M.deflated 0 0 ω; Q] / (T : ℝ)
    let Avar := fun s ↦ riccatiCoeff (Real.sqrt (γ * d * v)) (T : ℝ) s / (2 * d)
    let θ := fun s x ↦ -(A s) * x ^ 2 - B s * x - C s
    let p := (θ t q - θ t (if bid then q + z else q - z)) / z
    let c := if ξ = 0 then quoteConstB k else quoteConstA γ z k
    let δstar := if bid then mmQuoteBid Avar B z c t q else mmQuoteAsk Avar B z c t q
    let F := fun δ ↦ if ξ = 0 then Real.exp (-(k * δ)) * (δ - p)
      else Real.exp (-(k * δ)) * (1 - Real.exp (-(ξ * z * (δ - p))))
    ∀ δ, δ ≠ δstar → F δ < F δstar := by
  intro g A v Avar θ p c δstar F δ hδ
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hv : v = C₀ 0 0 := by
    dsimp only [v]
    rw [hCov.variance_deflated_gain_fin_one hQ hT, mul_div_cancel_right₀ _ hT']
  have hA : A = Avar := by
    funext s
    dsimp only [A, Avar]
    rw [mmMatrixValueCoeff_fin_one_eq hd, hv] <;> simp only [Matrix.diagonal_apply_eq, g]
  have hp : p = if bid then 2 * Avar t * q + Avar t * z + B t
      else -2 * Avar t * q + Avar t * z - B t := by
    rw [← hA]
    simpa only [mmQuoteBid, mmQuoteAsk, expIntensityQuote, add_zero] using
      quadratic_inventoryDifference_div A B C t q z hz.ne' bid
  have hopt : δstar = expIntensityQuote c p := by
    rw [hp]
    cases bid <;> simp [δstar, mmQuoteBid, mmQuoteAsk]
  have hne : δ ≠ expIntensityQuote c p := fun he ↦ hδ (he.trans hopt.symm)
  rw [hopt]
  rcases hξ with hξ | hξ
  · have hne' : δ ≠ expIntensityQuote (quoteConstB k) p := by simpa [c, hξ] using hne
    simpa [F, c, hξ] using objective_lt_at_expIntensityQuote_riskNeutral hk p hne'
  · have hξ0 : ξ ≠ 0 := by rw [hξ]; exact hγ.ne'
    have hne' : δ ≠ expIntensityQuote (quoteConstA γ z k) p := by simpa [c, hξ0] using hne
    simpa [F, c, hξ, hγ.ne'] using objective_lt_at_expIntensityQuote_cara hγ hz hk p hne'

end Market.HasCovarianceRate
end MathFinLib
