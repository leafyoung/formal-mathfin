/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.StockSuperhedge
public import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.MatrixBracket

/-!
# The American put over all admissible stock gains

The square-integrable Black–Scholes hedge is a general predictable integral against the
discounted stock. Conversely, every admissible gain stopped at exercise has nonpositive mean
under the model law.

## Main definitions

* `admissibleStockHedgeCapitals`: capitals funding discounted exercise from admissible gains
  in the discounted stock `pathAssets S 0 σ B` (`exp_neg_mul_pathAssets`).

## Main results

* `americanPut_isLeast_admissible_stock_hedge` gives the attained minimum, with any deterministic
  bound on loss allowed for the competing stock gains.

## References

* [I. Karatzas and S. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998]

## Tags

American put, admissible strategy, Black–Scholes, semimartingale integral, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Set Contracts.BlackScholes
open ItoIntegralL2 FilteredIto FilteredIto.LocalIto ItoIntegralAgainstMartingale
  LpMulIsometry ItoLocalMartingale AdaptedDrift
open scoped NNReal ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {B X : ℝ≥0 → Ω → ℝ} {K r σ S : ℝ} {F : Filtration ℝ≥0 m}

private theorem sub_initial_eq_localItoMod [IsProbabilityMeasure P] {T : ℝ≥0} {v : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B F P) (hc : ∀ ω, Continuous (B · ω))
    (hd : HasItoDifferential (.singleton hB) T X (fun _ _ ↦ 0) (fun _ ↦ v))
    (hv : PathwiseSquareIntegrable F T v) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω - X 0 ω = localItoMod hB hv t ω := by
  obtain ⟨x, a, w, hw, -, -, -, ha, he, hX⟩ := hd
  filter_upwards [hX, ha, localItoMod_congr hB hc hv (hw ()) (he ()),
    localItoMod_zero_ae hB hc (hw ())] with ω h1 h2 h3 h4 t ht
  have hzero (u : ℝ≥0) (hu : u ≤ T) : driftPath a u ω = 0 := by
    rw [driftPath_congr_ae (v := fun _ _ ↦ 0) h2 hu, driftPath_const, mul_zero]
  have hx := h1 0 zero_le
  rw [Fintype.sum_unique] at hx
  change X 0 ω = x ω + driftPath a 0 ω + localItoMod hB (hw ()) 0 ω at hx
  rw [hzero _ zero_le, add_zero, show localItoMod hB (hw ()) 0 ω = 0 from h4, add_zero] at hx
  rw [h1 t ht, hzero _ ht, add_zero, Fintype.sum_unique]
  change x ω + localItoMod hB (hw ()) t ω - X 0 ω = _
  rw [h3 t ht, hx]
  ring

/-- Initial capitals of general admissible predictable gains covering the deflated put reward
on the Brownian filtration augmented by the null sets. -/
noncomputable def admissibleStockHedgeCapitals (P : Measure Ω) (hm : ∀ t, Measurable (B t))
    (K r σ S : ℝ) (T : ℝ≥0) : Set ℝ :=
  {x | ∃ a Y, IsAdmissibleIntegral (nullAugmentation (natFiltration hm) P) P
    (pathAssets S 0 σ B) T a Y ∧
    ∀ᵐ ω ∂P, ∀ t ≤ T, putRewardAt B K r 0 σ S t ω ≤ x + Y t ω}

/-- At positive volatility and spot, the American put stopping value is the least capital
among all admissible predictable gains in the discounted stock. -/
theorem americanPut_isLeast_admissible_stock_hedge [IsProbabilityMeasure P] [P.IsComplete]
    (hB : IsMeasurablePathPreBrownian B P)
    (hc : ∀ ω, Continuous (B · ω)) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) : IsLeast (admissibleStockHedgeCapitals P hB.measurable K r σ S T)
      (americanPutValue P (natFiltration hB.measurable) B K r 0 σ S T) := by
  let F := natFiltration hB.measurable
  let G := nullAugmentation F P
  let A := pathAssets S 0 σ B
  let v := fun t ω ↦ σ * A () t ω
  let price := americanPutValue P F B K r 0 σ S T
  have hF := hB.isFilteredPreBrownian_natural
  have hG := (IsBrownianFamily.singleton hF).nullAugmentation.filtered ()
  have : G.IsComplete P := isComplete_nullAugmentation F
  have hA (i : Unit) : StronglyAdapted G (A i) :=
    fun t ↦ ((measurable_pathAssets_natFiltration hB.measurable S 0 σ i t).mono
      (show F t ≤ G t from le_sup_left) le_rfl).stronglyMeasurable
  have hAc (ω : Ω) : Continuous (A () · ω) := continuous_pathAssets hc S 0 σ ω
  have hd (u : ℝ≥0) : HasItoDifferential (.singleton hG) u (A ())
      (fun _ _ ↦ 0) (fun _ ↦ v) := by
    simpa only [zero_mul] using hasItoDifferential_pathAssets hG hc u S 0 σ
  have hM : IsLocalMartingale (A ()) G P :=
    HasItoDifferential.isLocalMartingale le_sup_right (fun _ ↦ hc) (hA ())
      (fun ω ↦ (hAc ω).isCadlag) (fun u ↦ ⟨_, hd u⟩)
  have hSig (i : Unit) : IsSigmaMartingale G P (A i) :=
    isSigmaMartingale_of_isLocalMartingale (by cases i; exact hM) (hA i)
      (fun ω ↦ by cases i; exact (hAc ω).isCadlag)
  constructor
  · have hv (u : ℝ≥0) : PathwiseSquareIntegrable G u v :=
      .ofContinuous (fun t ↦ (hA () t).const_mul σ) (fun ω ↦ continuous_const.mul (hAc ω))
    obtain ⟨Z, hZ, hZe⟩ := exists_isVectorIntegral_localItoMod_ae_eq hG hc hv
    have hZA : ∀ᵐ ω ∂P, ∀ t, Z t ω = A () t ω - A () 0 ω := by
      have he (n : ℕ) := (hZe n).mp ((sub_initial_eq_localItoMod hG hc (hd n) (hv n)).mono
        fun ω h₁ h₂ t ht ↦ (h₂ t ht).symm.trans (h₁ t ht).symm)
      filter_upwards [ae_all_iff.2 he] with ω h t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact h n t hn
    obtain ⟨ψ, X, hX, hXc, hX0, -, hh⟩ := americanPut_stock_superhedge hB hc hK hr hσ hS T
    let φ := mulLI (trimMeasureT (μ := P) T F)
      (Lp.stronglyMeasurable (stockVol hB hc T S σ)).measurable ψ
    let f := fun t ω ↦ φ (t, ω)
    have hf : MemLp (Function.uncurry f) 2 (trimMeasureT (μ := P) T F) := Lp.memLp φ
    have hf' : hf.toLp (Function.uncurry f) = φ := Lp.toLp_coeFn φ hf
    have hDX : HasItoDifferential (.singleton hG) T X (fun _ _ ↦ 0) (fun _ ↦ f) := by
      refine HasItoDifferential.of_ae_eq_add_itoProcessCLM hF hc le_rfl ?_
        IsStronglyPredictable.const (.of_forall fun _ ↦ integrableOn_zero)
        hf (.of_forall fun ω ↦ (hXc ω).continuousOn) fun t _ ↦ ?_
      · rw [show X 0 = 0 from funext hX0]
        exact measurable_const
      · rw [hf']
        filter_upwards [hX t] with ω h
        simpa [hX0 ω] using h
    obtain ⟨ψ', hψ', hψe⟩ := (hDX.noise ()).exists_pathwiseSquareIntegrable
    let cut := fun t ω ↦ cutIoc (fun _ : Ω ↦ T) (Function.uncurry ψ') (t, ω)
    have hcut (u : ℝ≥0) : PathwiseSquareIntegrable G u cut :=
      hψ'.cut (isStop_const T) (fun _ ↦ min_le_right _ _)
    have hcutEq : ∀ᵐ ω ∂P, ∀ᵐ t ∂timeMeasureT T, cut t ω = f t ω := by
      filter_upwards [hψe] with ω h
      filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t ht hm'
      rw [show cut t ω = ψ' t ω by
        exact cutIoc_of_le hm'.1 (WithTop.coe_le_coe.2 hm'.2), ht]
    have hDX' := hDX.congr (.of_forall fun _ _ _ ↦ rfl)
      (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl) (fun _ ↦ hcutEq.mono fun _ h ↦
        h.mono fun _ e ↦ e.symm)
    obtain ⟨Y, hY, hYe⟩ := exists_isVectorIntegral_localItoMod_ae_eq hG hc hcut
    have hYX : ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = X t ω := by
      filter_upwards [hYe T, sub_initial_eq_localItoMod hG hc hDX' (hcut T)] with ω h₁ h₂ t ht
      rw [← h₁ t ht, ← h₂ t ht, hX0, sub_zero]
    let H : ℝ≥0 × Ω → ℝ := Function.uncurry cut / Function.uncurry v
    have hV : ∀ z : ℝ≥0 × Ω, Function.uncurry v z ≠ 0 := fun z ↦
      (mul_pos hσ (mul_pos hS (Real.exp_pos _))).ne'
    have hH : StronglyMeasurable[G.predictable] H :=
      (hcut 0).predictable.div (hv 0).predictable
    have hcomp : H * Function.uncurry v = Function.uncurry cut := by
      funext z
      exact div_mul_cancel₀ _ (hV z)
    have hYZ := (hZ.assoc hH).2 (by simpa only [hcomp] using hY)
    have hYA := (isVectorIntegral_congr_integrator (fun _ ↦ hZ.isIntegrator)
      (fun i ↦ (hSig i).isIntegrator) (fun i ↦ by
        cases i
        filter_upwards [hZA] with ω h t
        simp only [h t, h 0, sub_self, sub_zero])).1 hYZ
    refine ⟨price, Y, ⟨⟨_, hYA⟩, ?_⟩, ?_⟩
    · filter_upwards [hh, hYX] with ω h₁ h₂ t ht
      have hp : 0 ≤ putRewardAt B K r 0 σ S t ω :=
        mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
      linarith [h₁ t ht, h₂ t ht]
    · filter_upwards [hh, hYX] with ω h₁ h₂ t ht
      rw [h₂ t ht]
      exact h₁ t ht
  · rintro x ⟨a, Y, hY, hh⟩
    have hBm := measurable_uncurry_of_continuous_of_measurable hc hB.measurable
    change stoppingValue P F (putRewardAt B K r 0 σ S) T ≤ x
    apply stoppingValue_le univ_nonempty
    intro θ _
    have hθ : IsStoppingTime G (fun ω ↦ (θ.time ω : WithTop ℝ≥0)) :=
      fun t ↦ (show F t ≤ G t from le_sup_left) _ (θ.stopping t)
    obtain ⟨H, hH⟩ := hY.exists_integrand
    have hfloor : ∀ᵐ ω ∂P, ∀ t ≤ T, -a ≤ stoppedProcess Y
        (fun ω ↦ (θ.time ω : WithTop ℝ≥0)) t ω := by
      filter_upwards [hY.le] with ω h t ht
      rw [stoppedProcess_coe]
      exact h _ ((min_le_left _ _).trans ht)
    obtain ⟨hint, hmean⟩ := (hH.stoppedProcess hθ).integrable_and_integral_nonpos hSig
      (integrable_const (-a)) hfloor
    have he : stoppedProcess Y (fun ω ↦ (θ.time ω : WithTop ℝ≥0)) T = fun ω ↦ Y (θ.time ω) ω :=
      funext fun ω ↦ by rw [stoppedProcess_coe, min_eq_right (θ.le_horizon ω)]
    rw [he] at hint hmean
    have hb := integral_mono_ae (putReward_integrable hBm P hK.le hr hS.le θ.measurable_time)
      ((integrable_const x).add hint) (hh.mono fun ω h ↦ h _ (θ.le_horizon ω))
    simp only [Pi.add_apply, integral_add (integrable_const x) hint, integral_const, probReal_univ,
      one_smul] at hb
    change (∫ ω, putReward B K r 0 σ S θ.time ω ∂P) ≤ x
    linarith

end MathFinLib.BlackScholes.AmericanPut.Stopping
