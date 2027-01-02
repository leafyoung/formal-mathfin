/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.HJMTenorVol
public import MathFinLib.Probability.Analysis.FiniteTranslates
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# The HJM volatilities that leave a finite state

In a Heath–Jarrow–Morton model with a deterministic volatility `σ(u,T)`, take the curve at a date
`t` up to the horizon `H`, less the initial curve and the drift integral `∫₀ᵗ α(u,T) du`. It is a
linear function of finitely many square integrable random variables exactly when the volatility is,
for each maturity `T ≥ t` and almost every `u ∈ (0,t]`, a finite sum of products `∑ᵢ ψᵢ(T) φᵢ(u)`.
The variables are then the Wiener integrals `∫₀ᵗ φᵢ dB`. The Wiener integral is an isometry, so it
keeps the dimension of a span.

Let the volatility depend on the time to maturity only, `σ(u,T) = g(T - u)`, with `g` continuous on
`[0,∞)`, and let `0 < t ≤ H`. This leaves the solutions `g` of linear differential equations with
constant coefficients. For one variable and `g 0 = 1` they are the exponentials, the Hull–White
volatility. That the solutions of higher order are exponentials times polynomials and trigonometric
functions is not proved here. The volatility `1/(1 + T - u)` has no finite state.

The dependence on the variables is linear, with deterministic loadings. A measurable dependence is
not considered.

## Main definitions

* `HJMModel.HasLinearState`: the curve at `t`, less the initial curve and the drift integral, is
  driven linearly by `n` square integrable variables.
* `HJMModel.noise`: the random part `∫₀ᵗ σ(u,T) dB_u` of the forward rate.
* `HJMModel.volSection`: the section `u ↦ σ(u,T)` of a deterministic volatility in `L²((0,t])`.

## Main results

* `HJMModel.memLp_section`, `HJMModel.noise_eq`: for `t ≤ H` the sections of a deterministic
  volatility are square integrable, and the random part is the Wiener integral of the section.
* `HJMModel.hasLinearState_tfae`: for a deterministic volatility and `t ≤ H`, a finite state, a
  finite rank of the random parts, a finite rank of the volatility and a sum of products are
  equivalent; `HJMModel.finrank_span_noise` is the equality of the two dimensions, and
  `HJMModel.hasLinearState_iff_sum_products` the product form.
* `HJMModel.fwd_eq_of_sum_products`: for such a volatility, the curve at a date `t ≤ H` from the
  state variables `∫₀ᵗ φᵢ dB`.
* `HJMModel.hasLinearState_iff_solvesLinearODE`: for `σ(u,T) = g(T - u)` with `g` continuous on
  `[0,∞)`, a state of `n` variables at one date `0 < t ≤ H` is a linear differential equation of
  order `n` for `g`.
* `HJMModel.hasLinearState_one_iff_exp`: for such a `g` with `g 0 = 1` and `0 < t ≤ H`, one variable
  is the exponential volatility.
* `HJMModel.not_hasLinearState_inv_one_add`: the volatility `1/(1 + T - u)` has no finite state at a
  date `0 < t ≤ H`.
* `HJMModel.exists_forall_not_hasLinearState`: over a Brownian motion with continuous paths, a model
  under the drift condition with volatility `1/(1 + T - u)`, so the previous result applies.
* `HJMModel.hasLinearState_one_of_maturity`: for a volatility `ψ(T)`, one state variable at each
  date `t ≤ H`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.2
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3

## Tags

Heath–Jarrow–Morton, finite-factor model, volatility rank, separable volatility, state variables,
Hull–White, Wiener integral, JEL E43, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.HJM.HJMModel

open ItoIntegralL2 WienerIntegralL2 FilteredIto FiniteTranslates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsMeasurablePathPreBrownian B μ}
  {H : ℝ≥0} (M : HJMModel μ hB H)

/-- **The curve at the date `t` is driven linearly by `n` variables**: there are `n` square
integrable random variables `Xᵢ` and deterministic loadings `ψᵢ(T)` with
`f(t,T) = f(0,T) + ∫₀ᵗ α(u,T) du + ∑ᵢ ψᵢ(T) Xᵢ` almost surely, for every maturity `T ≥ t`. The
initial curve and the drift integral stay outside the linear part and may be random. The forward
curve of the model is constrained only up to its horizon, so `t ≤ H` is meant. -/
def HasLinearState (t : ℝ≥0) (n : ℕ) : Prop :=
  ∃ (X : Fin n → Lp ℝ 2 μ) (ψ : Fin n → Ici t → ℝ), ∀ T : Ici t,
    M.fwd t T =ᵐ[μ] fun ω ↦ M.fwd 0 T ω + ∫ s in Ioc 0 t, M.drift s T ω ∂timeMeasure +
      ∑ i, ψ i T * X i ω

/-- **The random part of the forward rate** `f(t,T)`: the Itô integral `∫₀ᵗ σ(u,T) dB_u`, for
`t ≤ T` and `t ≤ H`. Past the horizon `H` the integrand is extended by zero. -/
noncomputable def noise (t T : ℝ≥0) : Lp ℝ 2 μ :=
  itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (M.volLp T)

section Deterministic

variable {M} {σ : ℝ≥0 → ℝ≥0 → ℝ} (hσ : ∀ s T ω, s ≤ T → M.vol s T ω = σ s T) {t : ℝ≥0}
  (ht : t ≤ H)

include hσ ht

/-- The section `u ↦ σ(u,T)` of a deterministic volatility is square integrable on `(0,t]`, for
`t ≤ T` and `t ≤ H`. -/
lemma memLp_section (T : Ici t) :
    MemLp (fun x : ℝ ↦ σ x.toNNReal T) 2 (volume.restrict (Ioc (0 : ℝ) t)) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let F : ℝ≥0 → ℝ := (Iic t).indicator fun s ↦ M.vol s T ω₀
  have hF : Measurable F :=
    ((M.vol_meas ω₀).comp (measurable_id.prodMk measurable_const)).indicator measurableSet_Iic
  have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1) 2 (trimMeasureT (μ := μ) H (natFiltration
      hB.measurable)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
    refine ((Lp.memLp (M.volLp T)).indicator (s := Prod.fst ⁻¹' Iic t)
      (WienerIntegralIto.measurable_fst_predictable _
        measurableSet_Iic).nullMeasurableSet).ae_eq ?_
    filter_upwards [M.volLp_ae T] with p hp
    by_cases hpt : p.1 ≤ t
    · simp only [F, indicator, mem_preimage, mem_Iic, hpt, ite_true, hp, hσ _ _ _ (hpt.trans T.2)]
    · simp only [F, indicator, mem_preimage, mem_Iic, hpt, ite_false]
  have hfst := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H (natFiltration
      hB.measurable)
  have h2 : MemLp F 2 (timeMeasureT H) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
    rw [← hfst.map_eq]
    exact (memLp_map_measure_iff hF.aestronglyMeasurable hfst.aemeasurable).2 h1
  have hcoe := WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon H
  have h3 : MemLp (fun x : ℝ ↦ F x.toNNReal) 2 (volume.restrict (Ioc (0 : ℝ) H)) := by
    rw [← hcoe.map_eq]
    refine (memLp_map_measure_iff (hF.comp measurable_real_toNNReal).aestronglyMeasurable
      hcoe.aemeasurable).2 ?_
    simpa only [Function.comp_def, Real.toNNReal_coe] using h2
  refine (h3.mono_measure (Measure.restrict_mono
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 ht)) le_rfl)).ae_eq ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
  have hxt : x.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hx.2
  simp only [F, indicator, mem_Iic, hxt, ite_true, hσ _ _ _ (hxt.trans T.2)]

/-- The section `u ↦ σ(u,T)` of a deterministic volatility as an element of `L²((0,t])`, for `t ≤ T`
and `t ≤ H`. -/
noncomputable def volSection (T : Ici t) : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t)) :=
  (memLp_section hσ ht T).toLp _

/-- For a deterministic volatility and `t ≤ H`, `t ≤ T`, the random part of `f(t,T)` is the Wiener
integral of the section `u ↦ σ(u,T)`. -/
lemma noise_eq (T : Ici t) :
    M.noise t T = wienerIntegralLp B hB.toIsPreBrownianReal t (volSection hσ ht T) := by
  refine WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB ht (M.volLp T) _
    (fun x ↦ σ x.toNNReal T) (memLp_section hσ ht T).coeFn_toLp ?_
  filter_upwards [M.volLp_ae T] with p hp hpt
  rw [hp, hσ _ _ _ (hpt.trans T.2), Real.toNNReal_coe]

/-- The span of the random parts is the isometric image of the span of the sections. -/
private lemma span_noise :
    Submodule.span ℝ (range fun T : Ici t ↦ M.noise t T) =
      (Submodule.span ℝ (range (volSection hσ ht))).map (wienerIntegralLp B hB.toIsPreBrownianReal
        t).toLinearMap := by
  rw [Submodule.map_span, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun T ↦ noise_eq hσ ht T))

omit hσ ht in
private lemma injective_wienerIntegralLp (hB : IsPreBrownianReal B μ) (t : ℝ≥0) :
    Function.Injective (wienerIntegralLp B hB t).toLinearMap :=
  (injective_iff_map_eq_zero _).2 fun f hf ↦ by
    rw [← norm_eq_zero, ← wienerIntegralLp_norm hB t f]
    exact norm_eq_zero.2 hf

/-- **The random parts of the curve span as many dimensions as the sections of the volatility.** For
a deterministic volatility and `t ≤ H`, the span in `L²(μ)` of the Itô integrals `∫₀ᵗ σ(u,T) dB_u`,
`T ≥ t`, and the span in `L²((0,t])` of the sections `u ↦ σ(u,T)` have the same dimension (`finrank`
is `0` on both sides when the dimension is infinite). -/
theorem finrank_span_noise :
    Module.finrank ℝ (Submodule.span ℝ (range fun T : Ici t ↦ M.noise t T)) =
      Module.finrank ℝ (Submodule.span ℝ (range (volSection hσ ht))) := by
  rw [span_noise hσ ht]
  exact (Submodule.equivMapOfInjective _ (injective_wienerIntegralLp hB.toIsPreBrownianReal t)
      _).finrank_eq.symm

/-- **A finite state is a finite rank is a sum of products.** Let the volatility be deterministic
and `t ≤ H`. These are equivalent, for each `n`:

* the curve at `t` is driven linearly by `n` square integrable variables (`HasLinearState`);
* the random parts `∫₀ᵗ σ(u,T) dB_u`, `T ≥ t`, span at most `n` dimensions of `L²(μ)`;
* the sections `u ↦ σ(u,T)`, `T ≥ t`, span at most `n` dimensions of `L²((0,t])`;
* `σ(u,T) = ∑ᵢ ψᵢ(T) φᵢ(u)` with `n` functions `φᵢ ∈ L²((0,t])`, for each `T ≥ t` and almost every
  `u ∈ (0,t]`.

So the least number of variables is the rank of the volatility, when that is finite. -/
theorem hasLinearState_tfae (n : ℕ) : List.TFAE [
    M.HasLinearState t n,
    Module.rank ℝ (Submodule.span ℝ (range fun T : Ici t ↦ M.noise t T)) ≤ n,
    Module.rank ℝ (Submodule.span ℝ (range (volSection hσ ht))) ≤ n,
    ∃ (φ : Fin n → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (ψ : Fin n → Ici t → ℝ),
      ∀ T : Ici t, (fun x : ℝ ↦ σ x.toNNReal T) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
        fun x ↦ ∑ i, ψ i T * φ i x] := by
  tfae_have 1 ↔ 2 := by
    have key (X : Fin n → Lp ℝ 2 μ) (ψ : Fin n → Ici t → ℝ) (T : Ici t) :
        M.noise t T = ∑ i, ψ i T • X i ↔ M.fwd t T =ᵐ[μ] fun ω ↦ M.fwd 0 T ω +
          ∫ s in Ioc 0 t, M.drift s T ω ∂timeMeasure + ∑ i, ψ i T * X i ω := by
      rw [Lp.eq_sum_smul_iff]
      constructor <;> intro h <;> filter_upwards [M.fwd_ito T t T.2 ht, h] with ω h1 h2
      · rw [h1, ← h2]
        rfl
      · exact add_left_cancel (h1.symm.trans h2)
    constructor
    · rintro ⟨X, ψ, h⟩
      exact Module.rank_span_range_le_of_eq_sum fun T ↦ (key X ψ T).2 (h T)
    · intro h
      obtain ⟨X, ψ, -, hX⟩ := Module.exists_mem_span_eq_sum_of_rank_le h
      exact ⟨X, ψ, fun T ↦ (key X ψ T).1 (hX T)⟩
  tfae_have 2 ↔ 3 := by
    have e := Submodule.equivMapOfInjective _ (injective_wienerIntegralLp hB.toIsPreBrownianReal t)
      (Submodule.span ℝ (range (volSection hσ ht)))
    rw [span_noise hσ ht, ← Cardinal.lift_le_nat_iff, ← e.lift_rank_eq, Cardinal.lift_le_nat_iff]
  tfae_have 3 ↔ 4 := by
    have key (φ : Fin n → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (ψ : Fin n → Ici t → ℝ)
        (T : Ici t) : volSection hσ ht T = ∑ i, ψ i T • φ i ↔
          (fun x : ℝ ↦ σ x.toNNReal T) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
            fun x ↦ ∑ i, ψ i T * φ i x := by
      have h := (memLp_section hσ ht T).coeFn_toLp
      rw [Lp.eq_sum_smul_iff]
      exact ⟨h.symm.trans, h.trans⟩
    constructor
    · intro h
      obtain ⟨φ, ψ, -, hφ⟩ := Module.exists_mem_span_eq_sum_of_rank_le h
      exact ⟨φ, ψ, fun T ↦ (key φ ψ T).1 (hφ T)⟩
    · rintro ⟨φ, ψ, h⟩
      exact Module.rank_span_range_le_of_eq_sum fun T ↦ (key φ ψ T).2 (h T)
  tfae_finish

/-- **A finite state is a sum of products**: for a deterministic volatility and `t ≤ H`, the curve
at `t` is driven linearly by `n` square integrable variables exactly when `σ(u,T) = ∑ᵢ ψᵢ(T) φᵢ(u)`
with `n` functions `φᵢ ∈ L²((0,t])`, for each `T ≥ t` and almost every `u ∈ (0,t]`. -/
theorem hasLinearState_iff_sum_products (n : ℕ) : M.HasLinearState t n ↔
    ∃ (φ : Fin n → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (ψ : Fin n → Ici t → ℝ),
      ∀ T : Ici t, (fun x : ℝ ↦ σ x.toNNReal T) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
        fun x ↦ ∑ i, ψ i T * φ i x :=
  (hasLinearState_tfae hσ ht n).out 1 4

/-- **The state variables are Wiener integrals.** Let the volatility be deterministic and `t ≤ H`.
If `σ(u,T) = ∑ᵢ ψᵢ(T) φᵢ(u)` with `φᵢ ∈ L²((0,t])` for each `T ≥ t` and almost every `u ∈ (0,t]`,
the state variables of `HasLinearState` are `Xᵢ = ∫₀ᵗ φᵢ dB`:
`f(t,T) = f(0,T) + ∫₀ᵗ α(u,T) du + ∑ᵢ ψᵢ(T) ∫₀ᵗ φᵢ dB` almost surely, for `T ≥ t`. -/
theorem fwd_eq_of_sum_products {n : ℕ} {φ : Fin n → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))}
    {ψ : Fin n → Ici t → ℝ}
    (h : ∀ T : Ici t, (fun x : ℝ ↦ σ x.toNNReal T) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
      fun x ↦ ∑ i, ψ i T * φ i x) (T : Ici t) :
    M.fwd t T =ᵐ[μ] fun ω ↦ M.fwd 0 T ω + ∫ s in Ioc 0 t, M.drift s T ω ∂timeMeasure +
      ∑ i, ψ i T * wienerIntegralLp B hB.toIsPreBrownianReal t (φ i) ω := by
  have h1 : volSection hσ ht T = ∑ i, ψ i T • φ i :=
    (Lp.eq_sum_smul_iff _ _ _).2 ((memLp_section hσ ht T).coeFn_toLp.trans (h T))
  have h2 : M.noise t T = ∑ i, ψ i T • wienerIntegralLp B hB.toIsPreBrownianReal t (φ i) := by
    rw [noise_eq hσ ht, h1, map_sum]
    simp_rw [map_smul]
  filter_upwards [M.fwd_ito T t T.2 ht, (Lp.eq_sum_smul_iff _ _ _).1 h2] with ω h3 h4
  rw [h3, ← h4]
  rfl

end Deterministic

section TimeToMaturity

variable {M} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {t : ℝ≥0} (ht0 : 0 < t) (ht : t ≤ H)

include hg ht0 ht

/-- **A volatility that depends on the time to maturity has a finite state exactly when it solves a
linear differential equation.** Let `σ(u,T) = g(T - u)` for `u ≤ T`, with `g` continuous on `[0,∞)`,
and let `0 < t ≤ H`. The curve at the date `t` is driven linearly by `n` square integrable variables
if and only if `g` solves a linear differential equation of order `n` with constant coefficients on
`[0,∞)`, which includes being `n` times continuously differentiable there. One date is enough. -/
theorem hasLinearState_iff_solvesLinearODE
    (hσ : ∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = g ((T : ℝ) - s)) (n : ℕ) :
    M.HasLinearState t n ↔ SolvesLinearODE n g := by
  constructor
  · intro h
    obtain ⟨e, ψ, he, hψ⟩ := Module.exists_mem_span_eq_sum_of_rank_le
      (((hasLinearState_tfae (σ := fun s T ↦ g ((T : ℝ) - s)) hσ ht n).out 1 3).1 h)
    have hsec (T : Ici t) : ContinuousOn (fun x : ℝ ↦ g ((T : ℝ≥0) - x.toNNReal)) (Icc 0 t) :=
      hg.comp (by fun_prop) fun x hx ↦ sub_nonneg.2 (NNReal.coe_le_coe.2
        ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans T.2))
    have hrep (k) : ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 t) ∧
        e k =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] f := by
      refine Submodule.span_induction (p := fun (e : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) _ ↦
        ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 t) ∧ e =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] f) ?_
        ⟨0, continuousOn_const, Lp.coeFn_zero _ _ _⟩ ?_ ?_ (he k)
      · rintro _ ⟨T, rfl⟩
        exact ⟨_, hsec T, (memLp_section hσ ht T).coeFn_toLp⟩
      · rintro a b - - ⟨f, hf, hf'⟩ ⟨f₁, hf₁, hf₁'⟩
        exact ⟨f + f₁, hf.add hf₁, (Lp.coeFn_add a b).trans (hf'.add hf₁')⟩
      · rintro c a - ⟨f, hf, hf'⟩
        exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c a).trans (hf'.const_smul c)⟩
    choose f hfc hf using hrep
    refine (exists_eq_sum_iff_solvesLinearODE hg ht0 n).1
      ⟨fun k (x : ℝ≥0) ↦ ψ k ⟨t + x, mem_Ici.2 le_self_add⟩,
        fun k (b : ℝ≥0) ↦ f k ((t : ℝ) - b), fun x b hb ↦ ?_⟩
    let T : Ici t := ⟨t + x, mem_Ici.2 le_self_add⟩
    have hae : (fun u : ℝ ↦ g ((T : ℝ≥0) - u.toNNReal)) =ᵐ[volume.restrict (Icc (0 : ℝ) t)]
        fun u ↦ ∑ k, ψ k T * f k u := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [(memLp_section hσ ht T).coeFn_toLp, (Lp.eq_sum_smul_iff _ _ _).1 (hψ T),
        ae_all_iff.2 hf] with u h1 h2 h3
      rw [← h1]
      refine h2.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [h3 k]
    have hbt : (b : ℝ) ≤ t := NNReal.coe_le_coe.2 hb
    have h1 := Measure.eqOn_Icc_of_ae_eq volume (NNReal.coe_pos.2 ht0).ne hae (hsec T)
      (continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hfc k))
      (⟨sub_nonneg.2 hbt, sub_le_self _ b.coe_nonneg⟩ : (t : ℝ) - b ∈ Icc (0 : ℝ) t)
    refine Eq.trans (congrArg g ?_) h1
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hbt)]
    simp only [T, NNReal.coe_add]
    ring
  · intro h
    obtain ⟨e, c, hc, hec⟩ := h.exists_eq_sum
    have hcc (k) : Continuous fun u : ℝ ↦ c k (t - u.toNNReal) := (hc k).comp (by fun_prop)
    refine (hasLinearState_iff_sum_products (σ := fun s T ↦ g ((T : ℝ) - s)) hσ ht n).2
      ⟨fun k ↦ WienerByParts.kernelLp (hcc k) t, fun k T ↦ e k (T - t), fun T ↦ ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_all_iff.2 fun k ↦ (WienerByParts.memLp_kernel (hcc k) t).coeFn_toLp] with u hu h1
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    simp_rw [WienerByParts.kernelLp, h1, ← hec]
    rw [NNReal.coe_sub (show t ≤ T from T.2), NNReal.coe_sub hut]
    congr 1
    ring

/-- **One state variable forces the exponential.** With `σ(u,T) = g(T - u)` for `u ≤ T`, `g`
continuous on `[0,∞)` and `g 0 = 1`, the curve at a date `0 < t ≤ H` is driven linearly by one
square integrable variable if and only if `g x = e^{-κx}` for a real `κ`. -/
theorem hasLinearState_one_iff_exp (h0 : g 0 = 1)
    (hσ : ∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = g ((T : ℝ) - s)) :
    M.HasLinearState t 1 ↔ ∃ κ : ℝ, ∀ x ∈ Ici (0 : ℝ), g x = Real.exp (-(κ * x)) :=
  (hasLinearState_iff_solvesLinearODE hg ht0 ht hσ 1).trans (solvesLinearODE_one_iff h0)

omit hg in
/-- **A smooth decaying volatility with no finite state**: with `σ(u,T) = 1/(1 + T - u)` for `u ≤ T`
the curve at a date `0 < t ≤ H` is not driven linearly by `n` square integrable variables, for any
`n`. -/
theorem not_hasLinearState_inv_one_add
    (hσ : ∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = (1 + ((T : ℝ) - s))⁻¹) (n : ℕ) :
    ¬ M.HasLinearState t n := by
  have hg : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Ici 0) :=
    ContinuousOn.inv₀ (by fun_prop) fun x (hx : 0 ≤ x) ↦ by positivity
  rw [hasLinearState_iff_solvesLinearODE hg ht0 ht hσ n]
  exact not_solvesLinearODE_inv_one_add n

omit hg ht0 in
/-- **A volatility that depends on the maturity date alone has one state variable**, whatever its
shape: if `σ(u,T) = ψ(T)` for `u ≤ T`, the curve at each date `t ≤ H` is driven linearly by one
square integrable variable. -/
theorem hasLinearState_one_of_maturity {ψ : ℝ≥0 → ℝ}
    (hσ : ∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = ψ T) : M.HasLinearState t 1 := by
  refine (hasLinearState_iff_sum_products (σ := fun _ T ↦ ψ T) hσ ht 1).2
    ⟨fun _ ↦ WienerByParts.kernelLp (continuous_const (y := (1 : ℝ))) t, fun _ T ↦ ψ T, fun T ↦ ?_⟩
  filter_upwards [(WienerByParts.memLp_kernel (continuous_const (y := (1 : ℝ))) t).coeFn_toLp]
    with u hu
  rw [Fin.sum_univ_one, WienerByParts.kernelLp, hu, mul_one]

end TimeToMaturity

/-- **An HJM model under the drift condition with no finite state at a positive date.** Over a
Brownian motion with continuous paths there is an HJM model with volatility `σ(u,T) = 1/(1 + T - u)`
for `u ≤ T` and `α*(s,T) = ½σ*(s,T)²`, whose curve at no date `0 < t ≤ H` is driven linearly by
finitely many square integrable variables. -/
theorem exists_forall_not_hasLinearState (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) :
    ∃ M : HJMModel μ hB H,
      (∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = (1 + ((T : ℝ) - s))⁻¹) ∧
      (∀ s T ω, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2) ∧
      ∀ t, 0 < t → t ≤ H → ∀ n, ¬ M.HasLinearState t n := by
  let g' : ℝ → ℝ := fun x ↦ -((1 + max x 0) ^ 2)⁻¹
  have hg' : Continuous g' := by
    refine (Continuous.inv₀ (by fun_prop) fun x ↦ ?_).neg
    have := le_max_right x 0
    positivity
  let g : ℝ → ℝ := fun x ↦ 1 + ∫ y in (0 : ℝ)..x, g' y
  have hg (x : ℝ) : HasDerivAt g (g' x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable _ _)
      (hg'.stronglyMeasurableAtFilter _ _) hg'.continuousAt).const_add 1
  have hval (x : ℝ) (hx : 0 ≤ x) : g x = (1 + x)⁻¹ := by
    have h1 : ∫ y in (0 : ℝ)..x, g' y = (1 + x)⁻¹ - (1 + 0)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ (1 + y)⁻¹)
        (fun y hy ↦ ?_) (hg'.intervalIntegrable _ _)
      rw [uIcc_of_le hx] at hy
      have hy0 := hy.1
      refine (((hasDerivAt_id' y).const_add 1).fun_inv (by positivity)).congr_deriv ?_
      simp only [g', max_eq_left hy0, neg_div, one_div]
    simp only [g, h1]
    ring
  let M := tenorVol hB hBc H hg hg' (continuous_const (y := (0 : ℝ)))
  have hv (s T : ℝ≥0) (ω) (hsT : s ≤ T) : M.vol s T ω = (1 + ((T : ℝ) - s))⁻¹ :=
    hval _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hsT))
  exact ⟨M, hv, tenorVol_starDrift_eq hB hBc H hg hg' _,
    fun t ht0 ht ↦ not_hasLinearState_inv_one_add ht0 ht hv⟩

end MathFinLib.HJM.HJMModel
