/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.CoxJoint
public import MathFinLib.Models.Rates.VasicekBondPrice
public import MathFinLib.Probability.Analysis.ExponentialDiscount
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureLaplace
public import MathFinLib.Probability.Laws.ExponentialClock
public import MathFinLib.Probability.Laws.ExponentialMGF

/-!
# Default times that share a jumping factor

The default intensities of several names share a factor `Y` that jumps and decays,
`λⁱ_t = aᵢ Y_t + Zⁱ_t` with `dY = −κY dt + dJ`, `Y₀ = y₀`, where `J` is a compound Poisson process
of rate `ℓ` with exponential jumps of mean `m`, and each `Zⁱ` is deterministic. A jump raises the
intensity of every name with `aᵢ > 0` at once. Each name defaults when its integrated intensity
reaches its own independent unit exponential clock, so given the market the names default
independently. Write `Λ_T = ∫₀ᵀ Y dt`. Throughout, `κ, m > 0` and `ℓ ≥ 0`; joint survival and the
fit also take finitely many names, `y₀, aᵢ ≥ 0`, and `Zⁱ ≥ 0` integrable on `(0, t]` for every `t`.

* **The integrated factor is a sum over the jumps** (`driftPath_jumpFactor`). With
  `B(t) = (1 − e^{−κt})/κ`, the coefficient `vasicekBondB` of the Vasicek bond price,
  `Λ_T = y₀ B(T) + ∫₀ᵀ B(T − s) dJ_s`.
* **Its transform is in closed form** (`integral_exp_neg_mul_driftPath_jumpFactor`). For `a ≥ 0` and
  `c = m a / κ`,
  `𝔼[e^{−aΛ_T}] = exp(−a y₀ B(T) + ℓ [ln((1 + c) e^{κT} − c) / (κ (1 + c)) − T])`.
  The proof is the Laplace functional of the Poisson random measure of the jumps, and an elementary
  integral.
* **Joint survival** (`measure_forall_lt_commonJump`):
  `P(τᵢ > T for all i ∈ I) = 𝔼[e^{−(∑ aᵢ) Λ_T}] ∏ e^{−∫₀ᵀ Zⁱ}`, the products and sums over `i ∈ I`.
* **The survival curves of the names are fitted exactly** (`existsUnique_commonJump_survival_eq`).
  Let each `Qᵢ` be positive and continuously differentiable on `[0, ∞)` with `Qᵢ(0) = 1`, and let
  `Qᵢ(t)/𝔼[e^{−aᵢΛ_t}]` be nonincreasing. Then exactly one family of continuous `Zⁱ ≥ 0` gives
  `P(τᵢ > T) = Qᵢ(T)` for every name and date. The source states the fit for any values of the
  parameters and does not state the monotonicity.

## The jumps

`J` is given by its jumps: a Poisson random measure `N` on `ℝ × ℝ` of intensity `ℓ dt ⊗ Exp(1/m)` on
`[0, ∞) × ℝ`, with a point `(s, x)` for a jump `x` at the time `s`, so that
`J_t = ∫_{(0,t] × ℝ} x N(ds, dx)`. There is one for every `ℓ ≥ 0` and `m > 0`
(`exists_isPoissonRandomMeasure`). `jumpFactor` is written out as a sum over the
jumps, and `jumpFactor_eq_sub_driftPath_add` says that it satisfies the equation in integral form.

## Independence given the market

The names default independently given the market, as for any family of hazard processes with one
clock each (`Models/Credit/CoxJoint.lean`).

## Main definitions

* `jumpFactor`: the common factor `Y`.
* `jumpFactorTransform`: the closed form of `𝔼[e^{−a ∫₀ᵀ Y}]`.
* `commonJumpIntensity`: the intensities `aᵢ Y + Zⁱ`.

## Main results

* `driftPath_jumpFactor`, `jumpFactor_eq_sub_driftPath_add`: the integrated factor and the equation
  of the factor.
* `integral_exp_neg_mul_driftPath_jumpFactor`: the transform of the integrated factor.
* `measure_forall_lt_commonJump`, `condExp_forall_lt_commonJump`: joint survival in the model, and
  its form given the market.
* `existsUnique_commonJump_survival_eq`: exactly one family of deterministic parts reproduces the
  survival curves of the names.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, (18.7),
  Calculation 18.5 and (18.8)

## Tags

credit risk, default dependence, common factor, affine jump intensity, shot noise, Cox process,
doubly stochastic default time, joint survival probability, conditional independence, calibration,
MSC 91G40, MSC 60G55, MSC 60G51, JEL G12, JEL G13
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open MathFinLib.AdaptedDrift MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

/-! ### The path of a factor that jumps and decays -/

section Factor

/-- The **jump factor**: it starts at `y₀`, decays at the rate `κ`, and each point `(s, x)` of `N`
adds a jump `x` at the time `s`,
`Y_t = y₀ e^{−κt} + ∫_{(0,t] × ℝ} e^{−κ(t−s)} x N(ds, dx)`. Where the jumps up to `t` are not
integrable, the integral is `0` by convention; for the Poisson jumps of this file that has
probability zero. -/
noncomputable def jumpFactor {Ω : Type*} (κ y₀ : ℝ) (N : Ω → Measure (ℝ × ℝ)) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  y₀ * rexp (-(κ * t))
    + ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, rexp (-(κ * (t - z.1))) * z.2 ∂N ω

/-- What almost every realisation of the jumps satisfies: finitely many jumps up to each date, with
a finite sum, and none negative. -/
private structure GoodJumps (n : Measure (ℝ × ℝ)) : Prop where
  finite : ∀ t : ℝ≥0, n (Ioc 0 (t : ℝ) ×ˢ univ) < ⊤
  integrableOn : ∀ t : ℝ≥0, IntegrableOn Prod.snd (Ioc 0 (t : ℝ) ×ˢ univ) n
  nonneg : ∀ᵐ z ∂n, 0 ≤ z.2

private theorem integral_decay_Ioc {κ : ℝ} (hκ : κ ≠ 0) {s t : ℝ} (hs : s ∈ Ioc 0 t) (x : ℝ) :
    ∫ u in Ioc 0 t, (Ici s).indicator (fun u ↦ rexp (-(κ * (u - s))) * x) u
      = vasicekBondB κ (t - s) * x := by
  have h1 : Ioc 0 t ∩ Ici s = Icc s t := by
    ext u
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun v ↦ rexp (-(κ * v))), sub_self,
    intervalIntegral_exp_neg_mul hκ, vasicekBondB]

private theorem GoodJumps.integral_decay {n : Measure (ℝ × ℝ)} (hn : GoodJumps n) {κ : ℝ}
    (hκ : 0 < κ) (t : ℝ≥0) :
    IntegrableOn (fun u : ℝ ↦ ∫ z in Ioc 0 u ×ˢ univ, rexp (-(κ * (u - z.1))) * z.2 ∂n)
        (Ioc 0 (t : ℝ)) ∧
      ∫ u in Ioc 0 (t : ℝ), ∫ z in Ioc 0 u ×ˢ univ, rexp (-(κ * (u - z.1))) * z.2 ∂n
        = ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂n := by
  set S : Set (ℝ × ℝ) := Ioc 0 (t : ℝ) ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioc.prod .univ
  have : IsFiniteMeasure (n.restrict S) := ⟨by simpa using hn.finite t⟩
  let F (u : ℝ) (z : ℝ × ℝ) : ℝ := (Ici z.1).indicator (fun u ↦ rexp (-(κ * (u - z.1))) * z.2) u
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1}.indicator
        fun p ↦ rexp (-(κ * (p.1 - p.2.1))) * p.2.2 := by
      ext p
      simp [F, Function.uncurry, indicator]
    rw [this]
    exact Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 (t : ℝ))).prod
      (n.restrict S)) := by
    refine ((hn.integrableOn t).norm.comp_snd _).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.2.1 ≤ p.1
    · simp only [Function.uncurry, F, indicator_of_mem (mem_Ici.2 hp), norm_mul,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le (sub_nonneg.2 hp))))
    · simp [Function.uncurry, F, hp]
  have hin (u : ℝ) (hu : u ∈ Ioc 0 (t : ℝ)) :
      ∫ z in S, F u z ∂n = ∫ z in Ioc 0 u ×ˢ univ, rexp (-(κ * (u - z.1))) * z.2 ∂n := by
    have h1 : F u = {z : ℝ × ℝ | z.1 ≤ u}.indicator fun z ↦ rexp (-(κ * (u - z.1))) * z.2 := by
      ext z
      simp [F, indicator]
    have h2 : S ∩ {z : ℝ × ℝ | z.1 ≤ u} = Ioc 0 u ×ˢ univ := by
      ext z
      exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, trivial⟩,
        fun h ↦ ⟨⟨⟨h.1.1, h.1.2.trans hu.2⟩, trivial⟩, h.1.2⟩⟩
    rw [h1, setIntegral_indicator (measurableSet_le measurable_fst measurable_const), h2]
  refine ⟨IntegrableOn.congr_fun hF.integral_prod_left hin measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hin, integral_integral_swap hF]
  exact setIntegral_congr_fun hS fun z hz ↦ integral_decay_Ioc hκ.ne' hz.1 z.2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)}
  {κ y₀ m : ℝ} {ℓ : ℝ≥0}

private theorem GoodJumps.integrableOn_jumpFactor {ω : Ω} (hn : GoodJumps (N ω)) (hκ : 0 < κ)
    (y₀ : ℝ) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ jumpFactor κ y₀ N s ω) (Ioc 0 t) timeMeasure :=
  (integrableOn_Ioc_of_continuousOn (by fun_prop : Continuous fun s : ℝ≥0 ↦
    y₀ * rexp (-(κ * s))).continuousOn).add
      (WienerIntegralIto.integrableOn_timeMeasure_coe_iff.2 (hn.integral_decay hκ t).1)

private theorem GoodJumps.driftPath_jumpFactor {ω : Ω} (hn : GoodJumps (N ω)) (hκ : 0 < κ)
    (y₀ : ℝ) (t : ℝ≥0) :
    driftPath (jumpFactor κ y₀ N) t ω = y₀ * vasicekBondB κ t
      + ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂N ω := by
  have h1 := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    fun u ↦ y₀ * rexp (-(κ * u))
  have h2 := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    fun u ↦ ∫ z in Ioc 0 u ×ˢ univ, rexp (-(κ * (u - z.1))) * z.2 ∂N ω
  rw [NNReal.coe_zero] at h1 h2
  rw [driftPath]
  unfold jumpFactor
  rw [integral_add (integrableOn_Ioc_of_continuousOn (by fun_prop : Continuous fun s : ℝ≥0 ↦
      y₀ * rexp (-(κ * s))).continuousOn)
      (WienerIntegralIto.integrableOn_timeMeasure_coe_iff.2 (hn.integral_decay hκ t).1),
    h1, h2, intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hκ.ne',
    intervalIntegral.integral_of_le t.coe_nonneg, (hn.integral_decay hκ t).2, vasicekBondB]

private theorem GoodJumps.jumpFactor_nonneg {ω : Ω} (hn : GoodJumps (N ω)) (hy₀ : 0 ≤ y₀) (κ : ℝ)
    (t : ℝ≥0) : 0 ≤ jumpFactor κ y₀ N t ω :=
  add_nonneg (mul_nonneg hy₀ (exp_pos _).le) (integral_nonneg_of_ae
    ((ae_restrict_of_ae hn.nonneg).mono fun _ h ↦ mul_nonneg (exp_pos _).le h))

private theorem ae_goodJumps (hm : 0 < m)
    (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P) :
    ∀ᵐ ω ∂P, GoodJumps (N ω) := by
  have hm' : 0 < m⁻¹ := inv_pos.2 hm
  have := isProbabilityMeasure_expMeasure hm'
  have hS (k : ℕ) : MeasurableSet (Ioc 0 (k : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have h1 (k : ℕ) : ∀ᵐ ω ∂P, N ω (Ioc 0 (k : ℝ) ×ˢ univ) < ⊤ := by
    refine ae_lt_top (hN.measurable_eval (hS k)) ?_
    rw [hN.lintegral_count (hS k), referenceIntensity_box le_rfl]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h2 (k : ℕ) : ∀ᵐ ω ∂P, ∫⁻ z in Ioc 0 (k : ℝ) ×ˢ univ, ‖z.2‖ₑ ∂N ω < ⊤ := by
    have hf : Measurable fun z : ℝ × ℝ ↦ ‖z.2‖ₑ := by fun_prop
    have hR := hN.restrict (hS k)
    refine ae_lt_top ((Measure.measurable_lintegral hf).comp hR.measurable) ?_
    rw [hR.lintegral_lintegral hf, referenceIntensity_restrict_Ioc_prod,
      lintegral_prod _ hf.aemeasurable]
    have hi : ∫⁻ x, ‖x‖ₑ ∂(ℓ • expMeasure m⁻¹) ≠ ⊤ := by
      rw [lintegral_smul_measure]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((memLp_id_expMeasure hm' 1).integrable le_rfl).2.ne
    simp only [Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioc]
    exact ENNReal.mul_ne_top hi ENNReal.ofReal_ne_top
  have h3 : ∀ᵐ ω ∂P, N ω (univ ×ˢ Iio 0) = 0 := by
    refine hN.ae_count_eq_zero (MeasurableSet.univ.prod measurableSet_Iio) ?_
    have h : expMeasure m⁻¹ (Iio 0) = 0 :=
      measure_mono_null (fun x (hx : x < 0) ↦ not_lt.2 hx.le) (ae_iff.1 (ae_expMeasure_pos hm'))
    rw [referenceIntensity, Measure.prod_prod, smul_apply, h, smul_zero, mul_zero]
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, h3] with ω h1 h2 h3
  have hk (t : ℝ≥0) : ∃ k : ℕ, Ioc 0 (t : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ioc 0 (k : ℝ) ×ˢ univ :=
    (exists_nat_ge (t : ℝ)).imp fun k hk ↦ prod_mono (Ioc_subset_Ioc_right hk) subset_rfl
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hk t
    exact (measure_mono hk).trans_lt (h1 k)
  · obtain ⟨k, hk⟩ := hk t
    exact IntegrableOn.mono_set ⟨measurable_snd.aestronglyMeasurable, h2 k⟩ hk
  · refine ae_iff.2 (measure_mono_null (fun z hz ↦ ?_) h3)
    exact ⟨trivial, not_le.1 hz⟩

variable (hκ : 0 < κ) (hm : 0 < m)
  (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P)
include hκ hm hN

/-- **The integrated factor is a sum over the jumps.** Let `N` be a Poisson random measure of
intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`: the jumps come at the rate `ℓ` and are exponential of mean
`m`. Let `κ > 0`. Almost surely, for every `t`,
`∫₀ᵗ Y ds = y₀ B(t) + ∫_{(0,t] × ℝ} B(t − s) x N(ds, dx)` with `B(t) = (1 − e^{−κt})/κ`. The initial
value `y₀` may have any sign. -/
theorem driftPath_jumpFactor (y₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, driftPath (jumpFactor κ y₀ N) t ω = y₀ * vasicekBondB κ t
      + ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂N ω :=
  (ae_goodJumps hm hN).mono fun _ hn t ↦ hn.driftPath_jumpFactor hκ y₀ t

/-- **The factor solves `dY = −κY dt + dJ`**, `Y₀ = y₀`, in integral form. Let `N` be a
Poisson random measure of intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`, and let `κ > 0`. Almost surely, for
every `t`, `Y_t = y₀ − κ ∫₀ᵗ Y ds + J_t`, where `J_t = ∫_{(0,t] × ℝ} x N(ds, dx)` is
the sum of the jumps up to `t`. The initial value `y₀` may have any sign. -/
theorem jumpFactor_eq_sub_driftPath_add (y₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, jumpFactor κ y₀ N t ω = y₀ - κ * driftPath (jumpFactor κ y₀ N) t ω
      + ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, z.2 ∂N ω := by
  filter_upwards [ae_goodJumps hm hN] with ω hn t
  have hS : MeasurableSet (Ioc 0 (t : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have hi : IntegrableOn (fun z : ℝ × ℝ ↦ rexp (-(κ * (t - z.1))) * z.2)
      (Ioc 0 (t : ℝ) ×ˢ univ) (N ω) := by
    refine Integrable.bdd_mul (c := 1) (hn.integrableOn t) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hS] with z hz
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le (sub_nonneg.2 hz.1.2)))
  have h1 : κ * ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂N ω
      = ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, z.2 ∂N ω
        - ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, rexp (-(κ * (t - z.1))) * z.2 ∂N ω := by
    rw [← integral_const_mul, ← integral_sub (hn.integrableOn t) hi]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [vasicekBondB]
    field_simp
  have h2 : κ * vasicekBondB κ t = 1 - rexp (-(κ * t)) := mul_div_cancel₀ _ hκ.ne'
  rw [hn.driftPath_jumpFactor hκ y₀ t, jumpFactor]
  linear_combination h1 + y₀ * h2

/-- The jump part of the integrated factor, measurable in `ω` also where `N ω` is a measure with no
integral. -/
private noncomputable def hazardJumps (κ : ℝ) (N : Ω → Measure (ℝ × ℝ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫⁻ z in Ioc 0 (t : ℝ) ×ˢ univ, ENNReal.ofReal (vasicekBondB κ (t - z.1) * z.2) ∂N ω).toReal

omit hκ hm in
private theorem measurable_hazardJumps (κ : ℝ) (t : ℝ≥0) : Measurable (hazardJumps κ N t) :=
  have := measurable_vasicekBondB κ
  ((Measure.measurable_lintegral (by fun_prop)).comp
    (hN.restrict (measurableSet_Ioc.prod .univ)).measurable).ennreal_toReal

omit hm hN in
private theorem GoodJumps.hazardJumps_eq {ω : Ω} (hn : GoodJumps (N ω)) (t : ℝ≥0) :
    hazardJumps κ N t ω = ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂N ω := by
  have hBm := measurable_vasicekBondB κ
  refine (integral_eq_lintegral_of_nonneg_ae ?_ (by fun_prop)).symm
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod .univ), ae_restrict_of_ae hn.nonneg]
    with z h1 h2
  exact mul_nonneg (vasicekBondB_nonneg hκ.le (sub_nonneg.2 h1.1.2)) h2

private theorem aemeasurable_integral_jumps (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ ∫ z in Ioc 0 (t : ℝ) ×ˢ univ, vasicekBondB κ (t - z.1) * z.2 ∂N ω) P :=
  (measurable_hazardJumps hN κ t).aemeasurable.congr
    ((ae_goodJumps hm hN).mono fun _ hn ↦ hn.hazardJumps_eq hκ t)

end Factor

/-! ### The transform of the integrated factor -/

section Transform

/-- The closed form `exp(−a y₀ B(T) + ℓ [ln((1 + c) e^{κT} − c) / (κ (1 + c)) − T])`, `c = m a / κ`,
of the transform `𝔼[e^{−a ∫₀ᵀ Y}]` of the integrated jump factor. It is the transform for
`κ, m > 0` and `ℓ, a, T ≥ 0` (`integral_exp_neg_mul_driftPath_jumpFactor`). At `κ = 0` the formula
divides by zero and its value has no meaning. -/
noncomputable def jumpFactorTransform (κ ℓ m y₀ a T : ℝ) : ℝ :=
  rexp (-(a * y₀ * vasicekBondB κ T)
    + ℓ * (log ((1 + m * a / κ) * rexp (κ * T) - m * a / κ) / (κ * (1 + m * a / κ)) - T))

variable {κ m a : ℝ}

private theorem integral_one_sub_inv (hκ : 0 < κ) (hma : 0 ≤ m * a) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (1 - (1 + m * (a * vasicekBondB κ (T - s)))⁻¹)
      = T - log ((1 + m * a / κ) * rexp (κ * T) - m * a / κ) / (κ * (1 + m * a / κ)) := by
  set c := m * a / κ
  have hc : 0 ≤ c := div_nonneg hma hκ.le
  have hD (s : ℝ) (hs : s ∈ uIcc 0 T) : 0 < (1 + c) * rexp (κ * s) - c := by
    nlinarith [one_le_exp (mul_nonneg hκ.le (uIcc_of_le hT ▸ hs).1)]
  have hB (s : ℝ) : 1 + m * (a * vasicekBondB κ s)
      = rexp (-(κ * s)) * ((1 + c) * rexp (κ * s) - c) := by
    have h : rexp (-(κ * s)) * rexp (κ * s) = 1 := by rw [← exp_add]; simp
    have h' : m * (a * vasicekBondB κ s) = c * (1 - rexp (-(κ * s))) := by
      simp only [vasicekBondB, c]
      ring
    linear_combination h' - (1 + c) * h
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ 1 - (1 + m * (a * vasicekBondB κ s))⁻¹),
    sub_self, sub_zero]
  simp only [hB, mul_inv, ← exp_neg, neg_neg]
  have hi : IntervalIntegrable (fun s ↦ 1 - rexp (κ * s) * ((1 + c) * rexp (κ * s) - c)⁻¹)
      volume 0 T := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.sub (ContinuousOn.mul
      (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ (hD s hs).ne')))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ s - log ((1 + c) * rexp (κ * s) - c) / (κ * (1 + c))) (fun s hs ↦ ?_) hi]
  · simp
  · have h1 : HasDerivAt (fun s ↦ (1 + c) * rexp (κ * s) - c) ((1 + c) * (rexp (κ * s) * κ)) s := by
      simpa using (((hasDerivAt_id s).const_mul κ).exp.const_mul (1 + c)).sub_const c
    refine ((hasDerivAt_id s).sub ((h1.log (hD s hs).ne').div_const (κ * (1 + c)))).congr_deriv ?_
    have h2 := (hD s hs).ne'
    have h3 : 1 + c ≠ 0 := by positivity
    field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {ℓ : ℝ≥0}

variable (hκ : 0 < κ) (hm : 0 < m) (ha : 0 ≤ a)
  (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P)
include hκ hm ha hN

private theorem lintegral_exp_neg_jumps (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (rexp (-(a * ∫ z in Ioc 0 (T : ℝ) ×ˢ univ,
        vasicekBondB κ (T - z.1) * z.2 ∂N ω))) ∂P
      = ENNReal.ofReal (rexp (ℓ * (log ((1 + m * a / κ) * rexp (κ * T) - m * a / κ)
        / (κ * (1 + m * a / κ)) - T))) := by
  have hm' : 0 < m⁻¹ := inv_pos.2 hm
  have := isProbabilityMeasure_expMeasure hm'
  have he {r : ℝ} (hr : 0 ≤ r) :
      EReal.exp (-(ENNReal.ofReal r : EReal)) = ENNReal.ofReal (rexp (-r)) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr, ← EReal.coe_neg, EReal.exp_coe]
  have hjump {u : ℝ} (hu : 0 ≤ u) :
      ∫ x, (1 - rexp (-(u * x))) ∂(ℓ • expMeasure m⁻¹) = ℓ * (1 - (1 + m * u)⁻¹) := by
    have hu' : -u < m⁻¹ := (neg_nonpos.2 hu).trans_lt hm'
    have h := mgf_id_expMeasure hm' hu'
    have hi := integrable_exp_mul_expMeasure hm' hu'
    simp only [mgf, id, neg_mul] at h hi
    have h1 : m⁻¹ - -u = m⁻¹ * (1 + m * u) := by field_simp; ring
    rw [integral_smul_nnreal_measure, integral_sub (integrable_const _) hi, h, integral_const,
      probReal_univ, NNReal.smul_def, smul_eq_mul, one_smul, h1, div_mul_cancel_left₀ hm'.ne']
  have hS : MeasurableSet (Ioc 0 (T : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have hBm := measurable_vasicekBondB κ
  have hR := hN.restrict hS
  rw [referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ] at hR
  let g (z : ℝ × ℝ) : ℝ := a * vasicekBondB κ (T - z.1) * z.2
  have hg : Measurable g := by fun_prop
  have hB (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) : 0 ≤ a * vasicekBondB κ (T - s) :=
    mul_nonneg ha (vasicekBondB_nonneg hκ.le (sub_nonneg.2 hs.2))
  have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (rexp (-(a * ∫ z in Ioc 0 (T : ℝ) ×ˢ univ,
        vasicekBondB κ (T - z.1) * z.2 ∂N ω)))
      = EReal.exp (-(∫⁻ z in Ioc 0 (T : ℝ) ×ˢ univ, ENNReal.ofReal (g z) ∂N ω : ℝ≥0∞)) := by
    filter_upwards [ae_goodJumps hm hN] with ω hn
    have h0 : 0 ≤ᵐ[(N ω).restrict (Ioc 0 (T : ℝ) ×ˢ univ)] g := by
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hn.nonneg] with z h1 h2
      exact mul_nonneg (hB _ h1.1) h2
    have hi : Integrable g ((N ω).restrict (Ioc 0 (T : ℝ) ×ˢ univ)) := by
      refine Integrable.bdd_mul (c := a * κ⁻¹) (hn.integrableOn T)
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem hS] with z hz
      rw [Real.norm_of_nonneg (hB _ hz.1), vasicekBondB, div_eq_mul_inv]
      gcongr
      exact mul_le_of_le_one_left (inv_pos.2 hκ).le (sub_le_self _ (exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0,
      he (integral_nonneg_of_ae h0), ← integral_const_mul]
    simp only [g, mul_assoc]
  have h0 : ∀ᵐ z ∂(volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹), 0 ≤ g z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.smul_absolutelyContinuous.ae_le (ae_expMeasure_pos hm'))] with z h1 h2
    exact mul_nonneg (hB _ h1) h2.le
  have h0' : ∀ᵐ z ∂(volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹),
      0 ≤ 1 - rexp (-g z) :=
    h0.mono fun z hz ↦ sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hz))
  have hi : Integrable (fun z ↦ 1 - rexp (-g z))
      ((volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹)) := by
    refine .of_bound (C := 1) (by fun_prop) (h0'.mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg hz]
    exact sub_le_self _ (exp_pos _).le
  have h2 : ∫⁻ z, (1 - EReal.exp (-(ENNReal.ofReal (g z) : EReal)))
        ∂(volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹)
      = ENNReal.ofReal (∫ z, (1 - rexp (-g z))
        ∂(volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi h0']
    refine lintegral_congr_ae (h0.mono fun z hz ↦ ?_)
    simp only [he hz]
    rw [ENNReal.ofReal_sub _ (exp_pos _).le, ENNReal.ofReal_one]
  have h3 : ∫ z, (1 - rexp (-g z)) ∂(volume.restrict (Ioc 0 (T : ℝ))).prod (ℓ • expMeasure m⁻¹)
      = -(ℓ * (log ((1 + m * a / κ) * rexp (κ * T) - m * a / κ) / (κ * (1 + m * a / κ)) - T)) := by
    rw [integral_prod _ hi,
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hjump (hB s hs),
      ← intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_const_mul,
      integral_one_sub_inv hκ (mul_nonneg hm.le ha) T.coe_nonneg]
    ring
  rw [lintegral_congr_ae h1, hR.lintegral_exp_neg_lintegral hg.ennreal_ofReal, h2,
    he (integral_nonneg_of_ae h0'), h3, neg_neg]

/-- **The transform of the integrated factor** (`BagariaFIDP`, (18.8)). Let `N` be a Poisson
random measure of intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`. For `κ > 0`, `a, T ≥ 0` and `c = m a / κ`,
`𝔼[e^{−a ∫₀ᵀ Y}] = exp(−a y₀ B(T) + ℓ [ln((1 + c) e^{κT} − c) / (κ (1 + c)) − T])`. The initial
value `y₀` may have any sign. -/
theorem integral_exp_neg_mul_driftPath_jumpFactor (y₀ : ℝ) (T : ℝ≥0) :
    ∫ ω, rexp (-(a * driftPath (jumpFactor κ y₀ N) T ω)) ∂P
      = jumpFactorTransform κ ℓ m y₀ a T := by
  have hBm := measurable_vasicekBondB κ
  have hS : MeasurableSet (Ioc 0 (T : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  rw [integral_congr_ae (g := fun ω ↦ rexp (-(a * y₀ * vasicekBondB κ T)) * rexp (-(a *
    ∫ z in Ioc 0 (T : ℝ) ×ˢ univ, vasicekBondB κ (T - z.1) * z.2 ∂N ω))) ?_, integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le) ?_,
    lintegral_exp_neg_jumps hκ hm ha hN, ENNReal.toReal_ofReal (exp_pos _).le, ← exp_add,
    jumpFactorTransform]
  · exact ((aemeasurable_integral_jumps hκ hm hN T).const_mul a).neg.exp.aestronglyMeasurable
  · filter_upwards [driftPath_jumpFactor hκ hm hN y₀] with ω h
    rw [h T, ← exp_add]
    congr 1
    ring

end Transform

/-! ### Names with a common jump factor -/

section Names

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)}
  {κ m y₀ : ℝ} {ℓ : ℝ≥0} {a : ι → ℝ} {Z : ι → ℝ≥0 → ℝ}

/-- The default intensities `λⁱ_t = aᵢ Y_t + Zⁱ_t` of names that share the jump factor `Y`, each
with its own deterministic part `Zⁱ`. -/
noncomputable def commonJumpIntensity (κ y₀ : ℝ) (N : Ω → Measure (ℝ × ℝ)) (a : ι → ℝ)
    (Z : ι → ℝ≥0 → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a i * jumpFactor κ y₀ N t ω + Z i t

private theorem GoodJumps.driftPath_commonJumpIntensity {ω : Ω} (hn : GoodJumps (N ω))
    (hκ : 0 < κ) (hZi : ∀ i t, IntegrableOn (Z i) (Ioc 0 t) timeMeasure) (i : ι) (t : ℝ≥0) :
    driftPath (commonJumpIntensity κ y₀ N a Z i) t ω
      = a i * driftPath (jumpFactor κ y₀ N) t ω + ∫ s in Ioc 0 t, Z i s ∂timeMeasure := by
  simp only [driftPath, commonJumpIntensity]
  rw [integral_add ((hn.integrableOn_jumpFactor hκ y₀ t).const_mul _) (hZi i t), integral_const_mul]

variable [Fintype ι] (hκ : 0 < κ) (hm : 0 < m) (hy₀ : 0 ≤ y₀)
  (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P)
  (ha : ∀ i, 0 ≤ a i) (hZ : ∀ i t, 0 ≤ Z i t)
  (hZi : ∀ i t, IntegrableOn (Z i) (Ioc 0 t) timeMeasure)
include hκ hm hy₀ hN ha hZ hZi

omit [Fintype ι] in
/-- The integrated intensities agree, on almost every path and at all dates, with hazard
processes. -/
private theorem exists_isHazardProcess_commonJump :
    ∃ Λ : ι → ℝ≥0 → Ω → ℝ, (∀ i, IsHazardProcess P (Filtration.const ℝ≥0 mΩ le_rfl) (Λ i)) ∧
      ∀ᵐ ω ∂P, ∀ i t, driftPath (commonJumpIntensity κ y₀ N a Z i) t ω = Λ i t ω := by
  let Λ (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := a i * (y₀ * vasicekBondB κ t + hazardJumps κ N t ω)
    + ∫ s in Ioc 0 t, Z i s ∂timeMeasure
  have hΛ : ∀ᵐ ω ∂P, ∀ i t, driftPath (commonJumpIntensity κ y₀ N a Z i) t ω = Λ i t ω := by
    filter_upwards [ae_goodJumps hm hN] with ω hn i t
    rw [hn.driftPath_commonJumpIntensity hκ hZi, hn.driftPath_jumpFactor hκ,
      ← hn.hazardJumps_eq hκ]
  have h0 : ∀ᵐ ω ∂P, ∀ i t, 0 ≤ commonJumpIntensity κ y₀ N a Z i t ω :=
    (ae_goodJumps hm hN).mono fun ω hn i t ↦
      add_nonneg (mul_nonneg (ha i) (hn.jumpFactor_nonneg hy₀ κ t)) (hZ i t)
  have hi : ∀ᵐ ω ∂P, ∀ i t,
      IntegrableOn (fun s ↦ commonJumpIntensity κ y₀ N a Z i s ω) (Ioc 0 t) timeMeasure :=
    (ae_goodJumps hm hN).mono fun ω hn i t ↦
      ((hn.integrableOn_jumpFactor hκ y₀ t).const_mul _).add (hZi i t)
  refine ⟨Λ, fun i ↦ ⟨fun t ↦ ?_, ?_, ?_, ?_⟩, hΛ⟩
  · exact ((((measurable_hazardJumps hN κ t).const_add _).const_mul _).add_const
      _).stronglyMeasurable
  · filter_upwards [hΛ, h0] with ω h h0 t
    exact h i t ▸ driftPath_nonneg (h0 i) t
  · filter_upwards [hΛ, h0, hi] with ω h h0 hi s t hst
    simpa only [h] using driftPath_le_driftPath (hi i t) (h0 i) hst
  · filter_upwards [hΛ, hi] with ω h hi t
    simpa only [h] using (continuous_driftPath_of_integrableOn (hi i)).continuousWithinAt

/-- **Joint survival with a common jump factor.** Let `N` be a Poisson random measure of
intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`, let `κ > 0` and `y₀, aᵢ ≥ 0`, and let each `Zⁱ ≥ 0` be
integrable on `(0, t]` for every `t`. With one independent unit exponential clock for each of
finitely many names,
`P(τᵢ > T for all i ∈ I) = 𝔼[e^{−(∑_{i ∈ I} aᵢ) ∫₀ᵀ Y}] ∏_{i ∈ I} e^{−∫₀ᵀ Zⁱ}`, where the mean is
the closed form `jumpFactorTransform`. -/
theorem measure_forall_lt_commonJump (I : Finset ι) (T : ℝ≥0) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)) {p | ∀ i ∈ I, (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N a Z i)) i p}
      = ENNReal.ofReal (jumpFactorTransform κ ℓ m y₀ (∑ i ∈ I, a i) T
        * ∏ i ∈ I, rexp (-∫ s in Ioc 0 T, Z i s ∂timeMeasure)) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_isHazardProcess_commonJump hκ hm hy₀ hN ha hZ hZi
  have h1 : ({p | ∀ i ∈ I, (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N a Z i)) i p}
        : Set (Ω × (ι → ℝ)))
      =ᵐ[P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)]
        {p | ∀ i ∈ I, (T : WithTop ℝ≥0) < jointDefaultTime Λ i p} := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    exact forall₂_congr fun i _ ↦ by rw [jointDefaultTime_congr (hp i)]
  rw [measure_congr h1, measure_forall_lt_jointDefaultTime hΛ I fun _ ↦ T,
    ← integral_exp_neg_mul_driftPath_jumpFactor hκ hm (Finset.sum_nonneg fun i _ ↦ ha i) hN,
    ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal ?_
      (ae_of_all _ fun _ ↦ mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le))]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_goodJumps hm hN, h] with ω hn h
    simp only [← h, hn.driftPath_commonJumpIntensity hκ hZi]
    rw [← exp_sum, ← exp_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
      neg_add]
  · have := hN.isProbabilityMeasure
    refine Integrable.mul_const (.of_bound (C := 1) ?_ ?_) _
    · have h2 : AEMeasurable (driftPath (jumpFactor κ y₀ N) T) P :=
        ((aemeasurable_integral_jumps hκ hm hN T).const_add (y₀ * vasicekBondB κ T)).congr
          ((driftPath_jumpFactor hκ hm hN y₀).mono fun ω h ↦ (h T).symm)
      exact (h2.const_mul _).neg.exp.aestronglyMeasurable
    · filter_upwards [ae_goodJumps hm hN] with ω hn
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Finset.sum_nonneg fun i _ ↦ ha i)
        (driftPath_nonneg (hn.jumpFactor_nonneg hy₀ κ) T)))

/-- **Joint survival given the market, with a common jump factor.** Let `N` be a Poisson random
measure of intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`, let `κ > 0` and `y₀, aᵢ ≥ 0`, and let each
`Zⁱ ≥ 0` be integrable on `(0, t]` for every `t`. With one independent unit exponential clock for
each of finitely many names,
`P(τᵢ > Tᵢ for all i ∈ I | market) = ∏_{i ∈ I} e^{−∫₀^{Tᵢ} λⁱ}` almost surely. The factor of name
`i` is its own conditional survival probability, the case `I = {i}`: given the market the names
default independently. -/
theorem condExp_forall_lt_commonJump (I : Finset ι) (T : ι → ℝ≥0) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))⟦{p | ∀ i ∈ I, (T i : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N a Z i)) i p} |
          mΩ.comap Prod.fst⟧
      =ᵐ[P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)]
        fun p ↦ ∏ i ∈ I, rexp (-driftPath (commonJumpIntensity κ y₀ N a Z i) (T i) p.1) := by
  have := hN.isProbabilityMeasure
  obtain ⟨Λ, hΛ, h⟩ := exists_isHazardProcess_commonJump hκ hm hy₀ hN ha hZ hZi
  have h' := (Measure.quasiMeasurePreserving_fst (μ := P)
    (ν := Measure.pi fun _ : ι ↦ expMeasure 1)).ae h
  refine (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set ?_)).trans
    ((condExp_forall_lt_jointDefaultTime hΛ I T).trans ?_)
  · filter_upwards [h'] with p hp
    exact forall₂_congr fun i _ ↦ by rw [jointDefaultTime_congr (hp i)]
  · filter_upwards [h'] with p hp
    simp only [hp]

end Names

/-! ### Fitting each name's survival curve -/

section Calibration

private theorem contDiffOn_jumpFactorTransform {κ m a : ℝ} (hκ : 0 < κ) (hma : 0 ≤ m * a)
    (ℓ y₀ : ℝ) : ContDiffOn ℝ 1 (jumpFactorTransform κ ℓ m y₀ a) (Ici 0) := by
  unfold jumpFactorTransform vasicekBondB
  have h : ContDiffOn ℝ 1 (fun T ↦ log ((1 + m * a / κ) * rexp (κ * T) - m * a / κ)) (Ici 0) :=
    ContDiffOn.log (by fun_prop) fun T hT ↦ ne_of_gt (by
      nlinarith [one_le_exp (mul_nonneg hκ.le hT), div_nonneg hma hκ.le])
  fun_prop

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)}
  {κ m y₀ : ℝ} {ℓ : ℝ≥0} {a : ι → ℝ} {Q : ι → ℝ → ℝ}

/-- **Exactly one choice of the deterministic parts fits every name's survival curve.** Let `N`
be a Poisson random measure of intensity `ℓ dt ⊗ Exp(1/m)`, `m > 0`, and let `κ > 0` and
`y₀, aᵢ ≥ 0`, with one independent unit exponential clock for each of finitely many names.
Let each `Qᵢ` be continuously differentiable and positive on `[0, ∞)` with `Qᵢ(0) = 1`, and let
`Qᵢ(t) / 𝔼[e^{−aᵢ ∫₀ᵗ Y}]`, the mean in the closed form `jumpFactorTransform`, be nonincreasing
there. Then there is exactly one family of continuous
`Zⁱ ≥ 0` for which `P(τᵢ > T) = Qᵢ(T)` for every name `i` and every `T ≥ 0`. -/
theorem existsUnique_commonJump_survival_eq [Fintype ι] (hκ : 0 < κ) (hm : 0 < m) (hy₀ : 0 ≤ y₀)
    (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P)
    (ha : ∀ i, 0 ≤ a i) (hQ : ∀ i, ContDiffOn ℝ 1 (Q i) (Ici 0)) (hQ0 : ∀ i, Q i 0 = 1)
    (hQpos : ∀ i t, 0 ≤ t → 0 < Q i t)
    (hanti : ∀ i, AntitoneOn (fun t ↦ Q i t / jumpFactorTransform κ ℓ m y₀ (a i) t) (Ici 0)) :
    ∃! Z : ι → ℝ≥0 → ℝ, (∀ i, Continuous (Z i) ∧ ∀ t, 0 ≤ Z i t) ∧ ∀ i (T : ℝ≥0),
      (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)) {p | (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N a Z i)) i p}
      = ENNReal.ofReal (Q i T) := by
  have hG (i : ι) (t : ℝ) : 0 < jumpFactorTransform κ ℓ m y₀ (a i) t := exp_pos _
  have hs {Z : ι → ℝ≥0 → ℝ} (hZ : ∀ i, Continuous (Z i) ∧ ∀ t, 0 ≤ Z i t) (i : ι) (T : ℝ≥0) :
      (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)) {p | (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N a Z i)) i p}
      = ENNReal.ofReal (jumpFactorTransform κ ℓ m y₀ (a i) T
        * rexp (-∫ s in Ioc 0 T, Z i s ∂timeMeasure)) := by
    simpa using measure_forall_lt_commonJump hκ hm hy₀ hN ha (fun i ↦ (hZ i).2)
      (fun i t ↦ integrableOn_Ioc_of_continuousOn (hZ i).1.continuousOn) {i} T
  have h0 (i : ι) : jumpFactorTransform κ ℓ m y₀ (a i) 0 = 1 := by
    simp [jumpFactorTransform, vasicekBondB]
  have hS (w : ℝ≥0 → ℝ) (T : ℝ≥0) : rexp (-∫ s in Ioc 0 T, w s ∂timeMeasure)
      = survivalFromIntensity (w ∘ Real.toNNReal) T := by
    rw [timeMeasure_Ioc_eq_interval (g := w)]
    rfl
  choose z hzc hz0 hz using fun i ↦ exists_survivalFromIntensity_eq
    ((hQ i).div (contDiffOn_jumpFactorTransform hκ (mul_nonneg hm.le (ha i)) ℓ y₀)
      fun t _ ↦ (hG i t).ne')
    (fun t ht ↦ div_pos (hQpos i t ht) (hG i t)) (by simp [hQ0, h0]) (hanti i)
  have hZ (i : ι) (T : ℝ≥0) : rexp (-∫ s in Ioc 0 T, z i s ∂timeMeasure)
      = Q i T / jumpFactorTransform κ ℓ m y₀ (a i) T := by
    rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le (z i)]
    exact hz i T T.coe_nonneg
  have hzc' (i : ι) : Continuous fun t : ℝ≥0 ↦ z i t := (hzc i).comp NNReal.continuous_coe
  refine ⟨fun i t ↦ z i t, ⟨fun i ↦ ⟨hzc' i, fun t ↦ hz0 i t⟩, fun i T ↦ ?_⟩,
    fun Z' ⟨hZ', h'⟩ ↦ funext fun i ↦ funext fun t ↦ ?_⟩
  · rw [hs (fun i ↦ ⟨hzc' i, fun t ↦ hz0 i t⟩), hZ, mul_div_cancel₀ _ (hG i T).ne']
  · have h2 : EqOn (Z' i ∘ Real.toNNReal) (z i) (Ici 0) := by
      refine eqOn_of_survivalFromIntensity_eq ((hZ' i).1.comp continuous_real_toNNReal) (hzc i)
        fun T hT ↦ ?_
      lift T to ℝ≥0 using hT
      have h1 := h' i T
      rw [hs hZ', ENNReal.ofReal_eq_ofReal_iff (mul_pos (hG i T) (exp_pos _)).le
        (hQpos i T T.coe_nonneg).le] at h1
      rw [← hS]
      refine Eq.trans ?_ (hz i T T.coe_nonneg).symm
      exact (eq_div_iff (hG i T).ne').2 (by rw [mul_comm]; exact h1)
    simpa using h2 t.coe_nonneg

end Calibration

end MathFinLib.Cox
