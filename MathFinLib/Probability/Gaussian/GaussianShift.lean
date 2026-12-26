/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia, axknxla, Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.HasLaw

/-!
# Shifting a standard normal, and smoothing by one

For `U ~ N(0, 1)` the law of `x + U` has the density `y ↦ ϕ(y − x)` and the null sets of Lebesgue
measure, for every `x`. So an almost-everywhere property of the line passes to `x + U` and back,
and the smoothed function `x ↦ E[p(x + U)]` moves its dependence on `x` into the smooth kernel.

The standard normal law, its density and the law of an independent pair are written `γ`, `ρ` and
`ν` in the scope `MathFinLib.StandardNormal`, declared here and opened where it is used.

The smoothing of a Borel function `p` is therefore differentiable, with derivative `E[U p(x + U)]`:
`hasDerivAt_integral_comp_add_gaussianReal_of_le_exp` assumes `|p y| ≤ A exp (B|y|)` almost
everywhere, and `hasDerivAt_integral_comp_add_gaussianReal` the linear bound `|p y| ≤ A|y| + C`.
`FeynmanKacHeatEquation.hasDerivAt_feynmanU_x` is the heat-flow version, for a continuous function
dominated by `exp` at any variance; here `p` need not be continuous, and the bound may fail on a
null set.

## Main results

* `lintegral_comp_add_gaussianReal`, `integral_comp_add_gaussianReal`: the integral of `G(x + U)`
  against the shifted density.
* `ae_comp_add_gaussianReal`, `ae_of_ae_comp_add_gaussianReal`: Lebesgue-almost-everywhere
  properties and almost sure properties of `x + U` are the same.
* `ae_add_mem_iff_of_indepFun`: for a nondegenerate normal `U` independent of `Z`, the pairs
  `(Z, x(Z) + U)` and `(Z, U)` have the same null sets.
* `ae_pi_gaussianReal_iff`: finitely many independent nondegenerate normal variables have, jointly,
  the null sets of Lebesgue measure.
* `integrable_comp_add_gaussianReal`: `p(x + U)` is integrable when `|p y| ≤ A|y| + C` a.e.
* `integrable_abs_add_mul_abs_add_mul_exp_neg_sq` and
  `integrable_abs_add_mul_abs_add_mul_exp_neg_mul_sq`: a product of two affine functions of `|z|`
  times `exp(−z²/4)`, resp. `exp(−e z²)` with `0 < e`, is integrable.
* `hasDerivAt_integral_comp_add_gaussianReal_of_le_exp`: `x ↦ E[p(x + U)]` has derivative
  `E[U p(x + U)]` when `|p y| ≤ A exp (B|y|)` a.e.
* `hasDerivAt_integral_comp_add_gaussianReal`: the same under the linear bound `|p y| ≤ A|y| + C`.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], Lemma 2.3, for the regression function of a Kyle model

## Tags

Gaussian smoothing, heat kernel, shifted normal law, differentiation under the integral, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StandardNormal

/-- The standard normal law `N(0, 1)`. The notations `γ`, `ρ` and `ν` are in the scope
`MathFinLib.StandardNormal`: write `open scoped MathFinLib.StandardNormal` to use them. -/
scoped notation "γ" => gaussianReal 0 1

/-- The density of the standard normal law. -/
scoped notation "ρ" => gaussianPDFReal 0 1

/-- The law of a pair of independent standard normal variables. -/
scoped notation "ν" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

end StandardNormal

open scoped MathFinLib.StandardNormal

/-- The Lebesgue integral of `G(x + U)` for `U ~ N(0, 1)`, against the shifted density. -/
lemma lintegral_comp_add_gaussianReal (x : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, G (x + u) ∂γ = ∫⁻ y, G y * ENNReal.ofReal (ρ (y - x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_add_left_eq_self (fun y ↦ G y * ENNReal.ofReal (ρ (y - x))) x]
  simp [gaussianPDF, mul_comm]

/-- The Bochner integral of `G(x + U)` for `U ~ N(0, 1)`, against the shifted density. -/
lemma integral_comp_add_gaussianReal (x : ℝ) (G : ℝ → ℝ) :
    ∫ u, G (x + u) ∂γ = ∫ y, ρ (y - x) * G y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_left_eq_self (fun y ↦ ρ (y - x) * G y) x]
  simp

/-- A property that holds Lebesgue-almost everywhere holds almost surely at `x + U`, for a
nondegenerate normal `U`. -/
lemma ae_comp_add_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ → Prop} (h : ∀ᵐ y, q y)
    (x : ℝ) : ∀ᵐ u ∂(gaussianReal m v), q (x + u) :=
  (gaussianReal_absolutelyContinuous m hv).ae_le
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae h)

/-- A property that holds almost surely at `x + U`, for one `x` and a nondegenerate normal `U`,
holds Lebesgue-almost everywhere. -/
lemma ae_of_ae_comp_add_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ → Prop} {x : ℝ}
    (h : ∀ᵐ u ∂(gaussianReal m v), q (x + u)) : ∀ᵐ y, q y := by
  have h1 := (gaussianReal_absolutelyContinuous' m hv).ae_le h
  have := (measurePreserving_add_left (volume : Measure ℝ) (-x)).quasiMeasurePreserving.ae h1
  simpa using this

/-- **Independent normal noise hides a predictable shift.** Let `U` be a nondegenerate normal
variable independent of `Z`. Then `x(Z) + U` and `U` have the same null sets jointly with `Z`, for
every Borel function `x`. -/
lemma ae_add_mem_iff_of_indepFun {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → E} {U : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : AEMeasurable Z μ) (hU : HasLaw U (gaussianReal m v) μ) (hZU : IndepFun Z U μ)
    {x : E → ℝ} (hx : Measurable x) {B : Set (E × ℝ)} (hB : MeasurableSet B) :
    (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔ ∀ᵐ ω ∂μ, (Z ω, U ω) ∈ B := by
  have key {x : E → ℝ} (hx : Measurable x) :
      (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔ ∀ᵐ z ∂μ.map Z, ∀ᵐ y, (z, y) ∈ B := by
    have hB' : MeasurableSet {w : E × ℝ | (w.1, x w.1 + w.2) ∈ B} :=
      hB.preimage (by fun_prop : Measurable fun w : E × ℝ ↦ (w.1, x w.1 + w.2))
    have h1 : (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔
        ∀ᵐ w ∂μ.map fun ω ↦ (Z ω, U ω), (w.1, x w.1 + w.2) ∈ B :=
      (ae_map_iff (hZ.prodMk hU.aemeasurable) hB').symm
    rw [h1, hZU.map_prod_eq_prod_map_map hZ hU.aemeasurable, hU.map_eq,
      Measure.ae_prod_iff_ae_ae hB']
    exact eventually_congr (.of_forall fun z ↦
      ⟨fun h ↦ ae_of_ae_comp_add_gaussianReal (m := m) (x := x z) (q := fun y ↦ (z, y) ∈ B) hv h,
        fun h ↦ ae_comp_add_gaussianReal (q := fun y ↦ (z, y) ∈ B) hv h (x z)⟩)
  rw [key hx, ← key measurable_const (x := fun _ ↦ 0)]
  simp only [zero_add]

/-- Finitely many independent nondegenerate normal variables have, jointly, the null sets of
Lebesgue measure. -/
lemma ae_pi_gaussianReal_iff {ι : Type*} [Fintype ι] {m : ι → ℝ} {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {q : (ι → ℝ) → Prop} :
    (∀ᵐ y ∂(Measure.pi fun i ↦ gaussianReal (m i) (v i)), q y) ↔ ∀ᵐ y, q y := by
  have hfin {n : ℕ} {μ σ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (σ i)]
      (h : ∀ i, μ i ≪ σ i) : Measure.pi μ ≪ Measure.pi σ := by
    induction n with
    | zero => rw [Measure.pi_of_empty μ, Measure.pi_of_empty σ]
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
        ← (measurePreserving_piFinSuccAbove σ 0).symm.map_eq]
      exact ((h 0).prod (ih fun i ↦ h _)).map (MeasurableEquiv.measurable _)
  have hpi {μ σ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (σ i)]
      (h : ∀ i, μ i ≪ σ i) : Measure.pi μ ≪ Measure.pi σ := by
    let e := (Fintype.equivFin ι).symm
    rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft σ e).map_eq]
    exact (hfin fun i ↦ h (e i)).map (MeasurableEquiv.measurable _)
  exact ⟨fun h ↦ (hpi fun i ↦ gaussianReal_absolutelyContinuous' (m i) (hv i)).ae_le h,
    fun h ↦ (hpi fun i ↦ gaussianReal_absolutelyContinuous (m i) (hv i)).ae_le h⟩

variable {p : ℝ → ℝ}

/-- A product of two affine functions of `|z|` is integrable against `exp(−b z²)`: for any real `c`
and `d` and any `0 < b`, `z ↦ (|z| + c) * (|z| + d) * exp(−b z²)` is integrable. -/
lemma integrable_abs_add_mul_abs_add_mul_exp_neg_mul_sq (c d b : ℝ) (hb : 0 < b) :
    Integrable fun z : ℝ ↦ (|z| + c) * (|z| + d) * Real.exp (-b * z ^ 2) := by
  have h0 : Integrable fun z : ℝ ↦ Real.exp (-b * z ^ 2) := integrable_exp_neg_mul_sq hb
  have h1 : Integrable fun z : ℝ ↦ |z| * Real.exp (-b * z ^ 2) :=
    (integrable_mul_exp_neg_mul_sq hb).abs.congr
      (ae_of_all _ fun z ↦ by simp only [abs_mul, Real.abs_exp])
  have h2 : Integrable fun z : ℝ ↦ z ^ 2 * Real.exp (-b * z ^ 2) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr
      (ae_of_all _ fun z ↦ by simp only [Real.rpow_two])
  refine ((h2.add (h1.const_mul (c + d))).add (h0.const_mul (c * d))).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply]; rw [← sq_abs z]; ring

/-- A product of two affine functions of `|z|` is integrable against `exp(−z²/4)`. -/
lemma integrable_abs_add_mul_abs_add_mul_exp_neg_sq (c d : ℝ) :
    Integrable fun z : ℝ ↦ (|z| + c) * (|z| + d) * Real.exp (-z ^ 2 / 4) :=
  (integrable_abs_add_mul_abs_add_mul_exp_neg_mul_sq c d (1 / 4) (by norm_num)).congr
    (ae_of_all _ fun z ↦ by simp only; rw [show -(1 / 4 : ℝ) * z ^ 2 = -z ^ 2 / 4 from by ring])

/-- **The Gaussian smoothing of a function of exponential growth is differentiable**: if
`|p y| ≤ A exp (B |y|)` almost everywhere, `x ↦ E[p(x + U)]` has derivative `E[U p(x + U)]` at every
point. -/
lemma hasDerivAt_integral_comp_add_gaussianReal_of_le_exp (hp : Measurable p) {A B : ℝ}
    (hg : ∀ᵐ y, |p y| ≤ A * Real.exp (B * |y|)) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u, p (x + u) ∂γ) (∫ u, u * p (x₀ + u) ∂γ) x₀ := by
  have hρ : Measurable ρ := measurable_gaussianPDFReal _ _
  have hρ0 : ∀ x, 0 ≤ ρ x := gaussianPDFReal_nonneg _ _
  have e1 : (fun x ↦ ∫ u, p (x + u) ∂γ) = fun x ↦ ∫ y, ρ (y - x) * p y :=
    funext fun x ↦ integral_comp_add_gaussianReal x p
  have e2 : ∫ u, u * p (x₀ + u) ∂γ = ∫ y, (y - x₀) * ρ (y - x₀) * p y := by
    have := integral_comp_add_gaussianReal x₀ fun y ↦ (y - x₀) * p y
    simp only [add_sub_cancel_left] at this
    rw [this]; congr 1 with y; ring
  rw [e1, e2]
  set K := (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) with hK
  set C := |A| * Real.exp (|B| * |x₀| + 4 * B ^ 2) with hC
  let bd : ℝ → ℝ := fun y ↦
    K * C * ((|y - x₀| + 1) * (|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2))
  have hbd : Integrable bd :=
    ((integrable_abs_add_mul_abs_add_mul_exp_neg_mul_sq 1 1 (1 / 8) (by norm_num)).comp_sub_right
      x₀).const_mul (K * C)
  have hρb : ∀ y x, |x - x₀| ≤ 1 → ρ (y - x) ≤ K * Real.exp (-(y - x₀) ^ 2 / 4) := by
    intro y x hx
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, hK]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (x - x₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - x₀)]
    nlinarith [sq_nonneg ((y - x) - (x - x₀))]
  have hg' : ∀ᵐ y, |p y| ≤ |A| * Real.exp (|B| * |x₀|) * Real.exp (|B| * |y - x₀|) := by
    filter_upwards [hg] with y hy
    have h1 : |y| ≤ |y - x₀| + |x₀| := by simpa using abs_add_le (y - x₀) x₀
    calc |p y| ≤ |A| * Real.exp (|B| * |y|) := by
          refine hy.trans ?_
          gcongr
          · exact le_abs_self A
          · exact le_abs_self B
      _ ≤ |A| * Real.exp (|B| * |x₀|) * Real.exp (|B| * |y - x₀|) := by
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg A)
          have := mul_le_mul_of_nonneg_left h1 (abs_nonneg B)
          linarith
  have hsq : ∀ z : ℝ, |B| * |z| ≤ z ^ 2 / 16 + 4 * B ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg (|z| - 8 * |B|), sq_abs z, sq_abs B]
  have hexp : ∀ z : ℝ, Real.exp (|B| * |z| - z ^ 2 / 4)
      ≤ Real.exp (4 * B ^ 2) * Real.exp (-(1 / 8) * z ^ 2) := by
    intro z
    rw [show -(1 / 8 : ℝ) * z ^ 2 = -z ^ 2 / 8 from by ring, ← Real.exp_add, Real.exp_le_exp]
    have h1 := hsq z
    linarith [sq_nonneg z]
  have hsplit : ∀ z : ℝ, Real.exp (|B| * |z| - z ^ 2 / 4)
      = Real.exp (-z ^ 2 / 4) * Real.exp (|B| * |z|) := fun z ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have ha : ∀ y, (1 : ℝ) ≤ |y - x₀| + 1 := fun y ↦ by linarith [abs_nonneg (y - x₀)]
  have hb : ∀ᵐ y, ∀ x ∈ Metric.ball x₀ 1, ‖(y - x) * ρ (y - x) * p y‖ ≤ bd y := by
    filter_upwards [hg'] with y hy x hx
    have hx : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact (Metric.mem_ball.1 hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ0 _)]
    have h1 : |y - x| ≤ |y - x₀| + 1 := by
      have := abs_sub_le y x₀ x; rw [abs_sub_comm x₀ x] at this; linarith
    calc |y - x| * ρ (y - x) * |p y|
        ≤ (|y - x₀| + 1) * (K * Real.exp (-(y - x₀) ^ 2 / 4))
            * (|A| * Real.exp (|B| * |x₀|) * Real.exp (|B| * |y - x₀|)) :=
          mul_le_mul (mul_le_mul h1 (hρb y x hx) (hρ0 _) (by positivity)) hy (abs_nonneg _)
            (by positivity)
      _ = K * (|A| * Real.exp (|B| * |x₀|))
            * ((|y - x₀| + 1)
              * (Real.exp (-(y - x₀) ^ 2 / 4) * Real.exp (|B| * |y - x₀|))) := by ring
      _ ≤ K * (|A| * Real.exp (|B| * |x₀|))
            * ((|y - x₀| + 1) * (Real.exp (4 * B ^ 2) * Real.exp (-(1 / 8) * (y - x₀) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((le_of_eq (hsplit (y - x₀)).symm).trans (hexp (y - x₀)))
            (by positivity)) (by positivity)
      _ = K * (|A| * (Real.exp (|B| * |x₀|) * Real.exp (4 * B ^ 2)))
            * ((|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2)) := by ring
      _ ≤ bd y := by
          simp only [bd, hC, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2)
              ≤ (|y - x₀| + 1) * ((|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (Real.exp_nonneg _) (ha y)) (by positivity)
            _ = (|y - x₀| + 1) * (|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2) := by ring
  have hi : Integrable fun y ↦ ρ (y - x₀) * p y := by
    refine hbd.mono' (by fun_prop) ?_
    filter_upwards [hg'] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 _)]
    calc ρ (y - x₀) * |p y|
        ≤ (K * Real.exp (-(y - x₀) ^ 2 / 4))
            * (|A| * Real.exp (|B| * |x₀|) * Real.exp (|B| * |y - x₀|)) :=
          mul_le_mul (hρb y x₀ (by simp)) hy (abs_nonneg _) (by positivity)
      _ = K * (|A| * Real.exp (|B| * |x₀|))
            * (Real.exp (-(y - x₀) ^ 2 / 4) * Real.exp (|B| * |y - x₀|)) := by ring
      _ ≤ K * (|A| * Real.exp (|B| * |x₀|))
            * (Real.exp (4 * B ^ 2) * Real.exp (-(1 / 8) * (y - x₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          ((le_of_eq (hsplit (y - x₀)).symm).trans (hexp (y - x₀))) (by positivity)
      _ = K * (|A| * (Real.exp (|B| * |x₀|) * Real.exp (4 * B ^ 2)))
            * Real.exp (-(1 / 8) * (y - x₀) ^ 2) := by ring
      _ ≤ bd y := by
          simp only [bd, hC, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.exp (-(1 / 8) * (y - x₀) ^ 2)
              ≤ (|y - x₀| + 1) * ((|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2)) :=
                (le_mul_of_one_le_left (Real.exp_nonneg _) (ha y)).trans
                  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_nonneg _) (ha y))
                    (by positivity))
            _ = (|y - x₀| + 1) * (|y - x₀| + 1) * Real.exp (-(1 / 8) * (y - x₀) ^ 2) := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bd)
    (F := fun x y ↦ ρ (y - x) * p y) (F' := fun x y ↦ (y - x) * ρ (y - x) * p y)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ by fun_prop) hi (by fun_prop) hb hbd ?_).2
  refine ae_of_all _ fun y x _ ↦ ?_
  have h := (HasDerivAt.comp x (hasDerivAt_gaussianPDFReal_zero_one (y - x))
    ((hasDerivAt_id' x).const_sub y)).mul_const (p y)
  refine h.congr_deriv ?_
  ring

/-- **The Gaussian smoothing of a function of linear growth is differentiable**: if
`|p y| ≤ A|y| + C` almost everywhere, `x ↦ E[p(x + U)]` has derivative `E[U p(x + U)]` at every
point. -/
lemma hasDerivAt_integral_comp_add_gaussianReal (hp : Measurable p) {A C : ℝ}
    (hg : ∀ᵐ y, |p y| ≤ A * |y| + C) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u, p (x + u) ∂γ) (∫ u, u * p (x₀ + u) ∂γ) x₀ := by
  refine hasDerivAt_integral_comp_add_gaussianReal_of_le_exp hp (A := |A| + |C|) (B := 1)
    (hg.mono fun y hy ↦ hy.trans ?_) x₀
  calc A * |y| + C ≤ |A| * |y| + |C| := by gcongr <;> exact le_abs_self _
    _ ≤ (|A| + |C|) * Real.exp (1 * |y|) := by
      have h1 : (1 : ℝ) ≤ Real.exp (1 * |y|) := Real.one_le_exp (by simp)
      have h2 : |y| ≤ Real.exp (1 * |y|) := by linarith [Real.add_one_le_exp (1 * |y|)]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg A))
        (le_mul_of_one_le_right (abs_nonneg C) h1)

/-- A function with `|p y| ≤ A|y| + C` almost everywhere is integrable at `x + U`. -/
lemma integrable_comp_add_gaussianReal (hp : Measurable p) {A C : ℝ}
    (hg : ∀ᵐ y, |p y| ≤ A * |y| + C) (x : ℝ) :
    Integrable (fun u ↦ p (x + u)) γ := by
  refine Integrable.mono' (g := fun u ↦ |A| * |u| + (|A| * |x| + C))
    ((((memLp_id_gaussianReal 1).integrable le_rfl).abs.const_mul |A|).add (integrable_const _))
    (by fun_prop : Measurable fun u ↦ p (x + u)).aestronglyMeasurable ?_
  filter_upwards [ae_comp_add_gaussianReal one_ne_zero hg x] with u hu
  rw [Real.norm_eq_abs]
  calc |p (x + u)| ≤ A * |x + u| + C := hu
    _ ≤ |A| * (|x| + |u|) + C := by
        gcongr
        · exact le_abs_self A
        · exact abs_add_le x u
    _ = _ := by ring

end MathFinLib
