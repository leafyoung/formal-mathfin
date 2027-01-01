/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An affine claim with unhedgeable Brownian risk

If the traded price is `S_t = B⁰_t + c t` and the payoff is `B⁰_T + B¹_T`, buy one share and put
`-c T` in discounted cash. The second Brownian motion remains as a martingale cost fluctuation
of variance `T` and orthogonal to the traded Brownian risk.
Under the normalized minimal martingale law the stopped price and the untraded residual are
both martingales, giving the price `-c T` for the affine payoff.
-/

@[expose] public section

namespace MathFinLib.Examples

open MeasureTheory ProbabilityTheory Filter
open AdaptedDrift FilteredIto FilteredIto.LocalIto
open scoped NNReal

/-- A claim with a unit traded exposure and an untraded residual of strictly positive second
moment. The initial cash is nonzero when the drift is nonzero. -/
theorem continuousDriftHedge {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω)) (c : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ G, IsVectorIntegral 𝓕 P (fun (_ : Unit) t ω ↦ B 0 t ω + c * t)
        (fun _ _ ↦ 1) G ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, G t ω = B 0 t ω + c * t) ∧
      Martingale (B 1) 𝓕 P ∧ (B 1 0 =ᵐ[P] 0) ∧ (∀ t, MemLp (B 1 t) 2 P) ∧
      Martingale (fun t ω ↦ B 1 t ω * B 0 t ω) 𝓕 P ∧
      (fun ω ↦ B 0 T ω + B 1 T ω) =ᵐ[P] (fun ω ↦ -(c * T) + G T ω + B 1 T ω) ∧
      0 < ∫ ω, B 1 T ω ^ 2 ∂P := by
  have hone (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕 t (fun _ _ ↦ 1) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  obtain ⟨G, hG, heG⟩ := exists_brownianDriftedGain (T := T) (K := ⟨|c|, abs_nonneg _⟩)
    (θ := fun _ _ ↦ c) (hB.filtered 0) (hBc 0) IsStronglyPredictable.const
    (fun _ _ ↦ le_rfl) hone
  have he : ∀ᵐ ω ∂P, ∀ t ≤ T, G t ω = B 0 t ω + c * t := by
    filter_upwards [heG, localItoMod_one (hB.filtered 0) (hBc 0) (hone T),
      (hB.law 0).eval_zero_ae_eq_zero] with ω hg hi hz t ht
    rw [hg t ht, hi t ht, hz, sub_zero]
    simp [driftPath_const, mul_comm]
  have hz := (hB.law 1).eval_zero_ae_eq_zero
  refine ⟨G, ?_, he, (hB.filtered 1).isMarkovMartingale.martingale, hz, hB.memLp 1,
    hB.martingale_mul (j := 1) (k := 0) (by decide), ?_, ?_⟩
  · have heS : (B 0 + driftPath (fun _ (_ : Ω) ↦ c)) = (fun t ω ↦ B 0 t ω + c * t) := by
      funext t ω
      simp [driftPath_const, mul_comm]
    have heH : (fun _ : Unit ↦ Function.uncurry (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ))) =
        fun _ _ ↦ 1 := by
      funext _ z
      rcases z with ⟨t, ω⟩
      rfl
    rw [heH] at hG
    simpa only [heS] using hG
  · filter_upwards [he] with ω hg
    rw [hg T le_rfl]
    ring
  · have hvar : ∫ ω, B 1 T ω ^ 2 ∂P = (T : ℝ) := by
      calc
        ∫ ω, B 1 T ω ^ 2 ∂P = ∫ ω, (B 1 T ω - B 1 0 ω) ^ 2 ∂P :=
          integral_congr_ae (hz.mono fun _ h ↦ by simp only [h, sub_zero])
        _ = (T : ℝ) := by
          simpa using ItoIsometryAdapted.integral_increment_sq (hB.law 1) (zero_le : 0 ≤ T)
    rw [hvar]
    exact_mod_cast hT

/-- The normalized minimal law prices the affine claim at `-c T`, which is nonzero for
nonzero drift and positive maturity. The physical residual still has positive second moment. -/
theorem continuousDriftHedge_minimalLawPrice {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω)) {c : ℝ} (hc : c ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (hrep : HasPredictableRepresentation hB T) :
    ∃ (Q : Measure Ω) (hcT : PathwiseSquareIntegrable 𝓕 T (fun _ _ ↦ c)),
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (contDoleansExp
        (localItoMod (hB.filtered 0) hcT T) (fun _ _ ↦ c) T ω)) ∧
      IsEquivProbMeasure P Q ∧ (∫ ω, (B 0 T ω + B 1 T ω) ∂Q) = -(c * T) ∧
      (∫ ω, (B 0 T ω + B 1 T ω) ∂Q) ≠ 0 ∧ 0 < ∫ ω, B 1 T ω ^ 2 ∂P := by
  obtain ⟨-, -, -, hB₁, hzero₁, hB₁₂, hprod, -, hrisk⟩ :=
    continuousDriftHedge hB hBc c hT
  obtain ⟨Q, hcT, hQ, hEquiv, hS, hpreserve⟩ :=
    exists_brownianMinimalMartingaleLaw (K := ⟨|c|, abs_nonneg _⟩)
      (θ := fun _ _ ↦ c) hB hBc hrep IsStronglyPredictable.const (fun _ _ ↦ le_rfl)
  let _ : IsProbabilityMeasure Q := hEquiv.isProb
  have horth : IsLocalMartingale (fun t ω ↦ B 1 (min t T) ω * B 0 (min t T) ω) 𝓕 P :=
    Martingale.IsLocalMartingale (martingale_min_of_martingale hprod T) fun ω ↦
      (((hBc 1 ω).mul (hBc 0 ω)).comp (continuous_id.min continuous_const)).isCadlag
  let S : ℝ≥0 → Ω → ℝ := B 0 + driftPath (fun _ _ ↦ c)
  let X : ℝ≥0 → Ω → ℝ := (fun t ↦ S (min t T)) + (fun t ↦ B 1 (min t T))
  have hX : Martingale X 𝓕 Q := hS.add (hpreserve (B 1) hB₁ (hBc 1) (hB₁₂ T) horth)
  have hX₀ : X 0 =ᵐ[Q] (0 : Ω → ℝ) := by
    filter_upwards [hEquiv.ac.ae_le (hB.law 0).eval_zero_ae_eq_zero, hEquiv.ac.ae_le hzero₁]
      with ω hz₀ hz₁
    simp only [X, S, min_eq_left (zero_le : 0 ≤ T), Pi.add_apply, Pi.zero_apply,
      driftPath_zero, hz₀, hz₁, add_zero]
  have hmean : ∫ ω, X T ω ∂Q = 0 := by
    calc
      _ = ∫ ω, X 0 ω ∂Q := by
        simpa only [setIntegral_univ] using
          (hX.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ).symm
      _ = _ := (integral_congr_ae hX₀).trans (by simp)
  have hpayoff : (fun ω ↦ B 0 T ω + B 1 T ω) = (fun ω ↦ X T ω - c * T) := by
    funext ω
    simp only [X, S, min_self, Pi.add_apply, driftPath_const]
    ring
  have hprice : ∫ ω, (B 0 T ω + B 1 T ω) ∂Q = -(c * T) := by
    rw [hpayoff, integral_sub (hX.integrable T) (integrable_const _), hmean]
    simp
  refine ⟨Q, hcT, hQ, hEquiv, hprice, ?_, hrisk⟩
  rw [hprice]
  exact neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast hT.ne'))

end MathFinLib.Examples
