/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.VonNeumannMorgenstern
public import MathFinLib.Pricing.FTAP.NoArbitrageLocal
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Process.Filtration

/-!
# A behavioural investor on the boundary of the parameter range has an infinite value

An investor of cumulative prospect theory values a terminal wealth `X` against a benchmark `B` by
`V₊ − V₋`, with `V_± = ∫₀^∞ w_±(P(u_±((X − B)^±) > y)) dy`: utilities `u_±` of gains and losses,
bounded by powers `x^α` from above and `x^β` from below, and distortions `w_±` of probabilities,
bounded by `p^γ` from above and `p^δ` from below. Rásonyi and Rodríguez-Villarreal note that
`α < β` and `α / γ ≤ β / δ` are necessary for the problem to be well posed in discrete time and
leave open whether they are sufficient.

On the boundary `α / γ = β / δ` they are not
(`exists_prospectPart_gain_eq_top_at_parameter_boundary`). The market is the one with which Carassus
and Rásonyi show, in §3, that `α / γ ≤ β / δ` is necessary: two dates, a first price increment
uniform on `[−1, 1]`, a second one `±1` with a fair independent sign, no benchmark and zero capital.
As in their example, the investor holds nothing over the first period and then an unbounded number
of shares read off the first increment. They take a power tail for that number. Here it is `16^m`
with probability of order `4^(−m) m^(−3/2)`, for `u₊ = x^(1/4)`, `u₋ = x^(1/2)`, `w₊ = p^(1/2)` and
`w₋ = p`. The losses are integrable after distortion, since `∑ m^(−3/2)` converges, and the gains
are not, since `∑ m^(−3/4)` diverges. Bounded strategies with finite `V₊` have values above every
bound.

**Only the boundary is settled here. Whether `α < β` and `α / γ < β / δ` suffice, outside the cases
which the source proves, stays open.** The example has one asset and two dates.

## Main definitions

* `prospectPart`: the distorted tail integral `V_±`, with values in `[0, ∞]`.
* `IsPowerBoundedPreference`: utilities and distortions bounded by powers (Assumption 2.2).
* `HasUniformNoArbitrageStep`: over one period every position loses at least `κ` per share with
  conditional probability at least `β` (Assumption 2.1, one asset).

## Main results

* `prospectPart_id_eq_expectedUtility`: without distortion, on a finite state space, each side is an
  expected utility.
* `noArbitrage_of_hasUniformNoArbitrageStep`: the uniform condition in each period gives the no
  arbitrage of the fundamental theorem.
* `exists_prospectPart_gain_eq_top_at_parameter_boundary`: a market and preferences with
  `α < β` and `α / γ = β / δ` in which an admissible strategy has `V₊ = ∞`.

## References

* [Rásonyi and Rodríguez-Villarreal, *Optimal investment under behavioural criteria: a dual
  approach*][RasonyiRodriguezVillarreal2015], §3
* [Carassus and Rásonyi, *On optimal investment for a behavioural investor in multiperiod
  incomplete market models*][CarassusRasonyi2015], §3, the market of the example

## Tags

cumulative prospect theory, probability distortion, behavioural portfolio choice, well-posedness,
MSC 91G10, MSC 91B16, JEL G11, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ mΩ}

/-- The **prospect value of one side**, `∫₀^∞ w(P(u(Y) > y)) dy`: the Choquet integral of `u(Y)`
under the distorted probability `w ∘ P`. It is `∞` when the integral diverges. -/
noncomputable def prospectPart (P : Measure Ω) (w u : ℝ → ℝ) (Y : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (w (P.real {ω | y < u (Y ω)}))

/-- **Without distortion the prospect value of one side is an expectation**, of the utility of the
gains or of the losses. -/
theorem prospectPart_id_eq_lintegral [IsFiniteMeasure P] {u : ℝ → ℝ} {Y : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u (Y ω)) (hm : AEMeasurable (fun ω ↦ u (Y ω)) P) :
    prospectPart P id u Y = ∫⁻ ω, ENNReal.ofReal (u (Y ω)) ∂P := by
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hu) hm]
  exact lintegral_congr fun y ↦ ofReal_measureReal

/-- **Without distortion, on a finite probability space, the prospect value of one side is an
expected utility.** -/
theorem prospectPart_id_eq_expectedUtility [Fintype Ω] [MeasurableSingletonClass Ω]
    [IsFiniteMeasure P] {u : ℝ → ℝ} {Y : Ω → ℝ} (hu : ∀ ω, 0 ≤ u (Y ω)) :
    prospectPart P id u Y =
      ENNReal.ofReal (expectedUtility Finset.univ (fun ω ↦ u (Y ω)) fun ω ↦ P.real {ω}) := by
  rw [prospectPart_id_eq_lintegral hu (measurable_of_finite _).aemeasurable,
    expectedUtility_univ_real_eq_integral,
    ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ hu)]

/-- Utilities `u₊`, `u₋` and distortions `w₊`, `w₋` bounded by the powers `α`, `β`, `γ`, `δ`. -/
structure IsPowerBoundedPreference (α β γ δ : ℝ) (uGain uLoss wGain wLoss : ℝ → ℝ) : Prop where
  pos : 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ
  measurable : Measurable uGain ∧ Measurable uLoss ∧ Measurable wGain ∧ Measurable wLoss
  utility_nonneg : ∀ x, 0 ≤ x → 0 ≤ uGain x ∧ 0 ≤ uLoss x
  utility_zero : uGain 0 = 0 ∧ uLoss 0 = 0
  distortion_mem : ∀ p ∈ Icc (0 : ℝ) 1, wGain p ∈ Icc (0 : ℝ) 1 ∧ wLoss p ∈ Icc (0 : ℝ) 1
  distortion_zero : wGain 0 = 0 ∧ wLoss 0 = 0
  distortion_one : wGain 1 = 1 ∧ wLoss 1 = 1
  gain_le : ∃ k > 0, ∀ x, 0 ≤ x → uGain x ≤ k * (x ^ α + 1)
  le_loss : ∃ k > 0, ∀ x, 0 ≤ x → k * (x ^ β - 1) ≤ uLoss x
  wGain_le : ∃ g > 0, ∀ p ∈ Icc (0 : ℝ) 1, wGain p ≤ g * p ^ γ
  le_wLoss : ∃ g > 0, ∀ p ∈ Icc (0 : ℝ) 1, g * p ^ δ ≤ wLoss p

/-- **One period of uniform no-arbitrage**: whatever is held over `(t, t + 1]`, with conditional
probability at least `β` the loss is at least `κ` per share held. -/
def HasUniformNoArbitrageStep (P : Measure Ω) (𝓕 : Filtration ℕ mΩ) (ΔS : ℕ → Ω → ℝ) (t : ℕ)
    (κ β : ℝ) : Prop :=
  ∀ ξ : Ω → ℝ, Measurable[𝓕 t] ξ → ∀ᵐ ω ∂P,
    β ≤ (P[{ω | ξ ω * ΔS (t + 1) ω ≤ -(κ * |ξ ω|)}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]) ω

/-- **Uniform no-arbitrage over a period gives no arbitrage in that period.** A position whose gain
is almost surely nonnegative loses nothing, so it is zero almost surely. -/
theorem HasUniformNoArbitrageStep.noArbitrageAt [IsFiniteMeasure P] {S ΔS : ℕ → Ω → ℝ} {t : ℕ}
    {κ β : ℝ} (h : HasUniformNoArbitrageStep P 𝓕 ΔS t κ β) (hκ : 0 < κ) (hβ : 0 < β)
    (hm : Measurable (ΔS (t + 1))) (hS : ∀ ω, ΔS (t + 1) ω = S (t + 1) ω - S t ω) :
    NoArbitrageAt 𝓕 P S t := by
  intro θ hθ hnn
  have hθ' : Measurable θ := hθ.measurable.mono (𝓕.le t) le_rfl
  have hN : MeasurableSet[𝓕 t] {ω | θ ω ≠ 0} := hθ.measurable (measurableSet_singleton 0).compl
  have hA : MeasurableSet {ω | θ ω * ΔS (t + 1) ω ≤ -(κ * |θ ω|)} :=
    measurableSet_le (hθ'.mul hm) ((continuous_abs.measurable.comp hθ').const_mul κ).neg
  have h0 : ∫ ω in {ω | θ ω ≠ 0}, {ω | θ ω * ΔS (t + 1) ω ≤ -(κ * |θ ω|)}.indicator
      (fun _ ↦ (1 : ℝ)) ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem (𝓕.le t _ hN)] with ω hω hne
    refine indicator_of_notMem (fun hmem : θ ω * ΔS (t + 1) ω ≤ -(κ * |θ ω|) ↦ ?_) _
    have hω' : 0 ≤ θ ω * ΔS (t + 1) ω := by
      simpa [hS, mul_comm] using hω
    linarith [mul_pos hκ (abs_pos.2 hne)]
  have h1 : β * P.real {ω | θ ω ≠ 0} ≤ 0 := by
    refine le_trans ?_ ((setIntegral_condExp (𝓕.le t)
      ((integrable_const (1 : ℝ)).indicator hA) hN).trans h0).le
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_ae (integrable_const β).integrableOn integrable_condExp.integrableOn
      (h θ hθ.measurable)
  have h2 : P {ω | θ ω ≠ 0} = 0 :=
    (measureReal_eq_zero_iff).1 (le_antisymm (nonpos_of_mul_nonpos_right h1 hβ) measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω
  simp [not_not.1 hω]

/-- **Uniform no-arbitrage in each period gives no arbitrage up to the horizon**, for an adapted
price: Assumption 2.1 is stronger than the condition of the fundamental theorem. -/
theorem noArbitrage_of_hasUniformNoArbitrageStep [IsFiniteMeasure P] {S ΔS : ℕ → Ω → ℝ} {T : ℕ}
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hΔ : ∀ t < T, ∀ ω, ΔS (t + 1) ω = S (t + 1) ω - S t ω)
    (h : ∀ t < T, ∃ κ > 0, ∃ β > 0, HasUniformNoArbitrageStep P 𝓕 ΔS t κ β) :
    NoArbitrage 𝓕 P S T := by
  refine noArbitrage_of_noArbitrageLocal hS fun t ht ↦ ?_
  obtain ⟨κ, hκ, β, hβ, hstep⟩ := h t ht
  refine hstep.noArbitrageAt hκ hβ ?_ (hΔ t ht)
  rw [funext (hΔ t ht)]
  exact ((hS (t + 1) ht).measurable.mono (𝓕.le _) le_rfl).sub
    ((hS t ht.le).measurable.mono (𝓕.le _) le_rfl)

/-! ### The market and the strategy -/

namespace BehaviouralExample

/-- The uniform law on `[−1, 1]`. -/
private noncomputable def uniform : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1)

private noncomputable def coin : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

private noncomputable def law : Measure (ℝ × ℝ) := uniform.prod coin

private instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private instance : IsProbabilityMeasure coin := by
  constructor
  rw [coin, smul_apply, add_apply, measure_univ, measure_univ, one_add_one_eq_two,
    smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private lemma uniform_real {s : Set ℝ} (hs : s ⊆ Icc (-1) 1) :
    uniform.real s = volume.real s / 2 := by
  rw [uniform, measureReal_ennreal_smul_apply, measureReal_def,
    Measure.restrict_eq_self _ hs, ← measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    inv_mul_eq_div]

private def field : Filtration ℕ (inferInstance : MeasurableSpace (ℝ × ℝ)) where
  seq t := if t = 0 then ⊥ else if t = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' s t hst := by
    dsimp only
    split_ifs <;> first
      | exact le_rfl
      | exact bot_le
      | exact measurable_fst.comap_le
      | omega
  le' t := by
    split_ifs
    exacts [bot_le, measurable_fst.comap_le, le_rfl]

private def increment (t : ℕ) (ω : ℝ × ℝ) : ℝ := if t = 1 then ω.1 else if t = 2 then ω.2 else 0

/-- The probability of the `m`-th level, `4^(−m) m^(−3/2)`. -/
private noncomputable def weight (m : ℕ) : ℝ := (4 ^ m * (m * √m))⁻¹

private lemma weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  have : (0 : ℝ) < m := Nat.cast_pos.2 hm
  unfold weight
  positivity

private lemma weight_le_one {m : ℕ} (hm : 0 < m) : weight m ≤ 1 := by
  have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h2 : (1 : ℝ) ≤ √m := Real.one_le_sqrt.2 h1
  exact inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le h1 h2))

private lemma weight_anti {j m : ℕ} (hj : 0 < j) (h : j ≤ m) : weight m ≤ weight j := by
  have : (0 : ℝ) < j := Nat.cast_pos.2 hj
  unfold weight
  gcongr
  norm_num

private lemma exists_level (x : ℝ) : ∃ n : ℕ, x = 0 ∨ weight (n + 1) < |x| := by
  by_cases hx : x = 0
  · exact ⟨0, .inl hx⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.2 hx) (show (4⁻¹ : ℝ) < 1 by norm_num)
  refine ⟨n, .inr (lt_of_le_of_lt ?_ hn)⟩
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := Nat.one_le_cast.2 n.succ_pos
  rw [weight, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  calc (4 : ℝ) ^ n ≤ 4 ^ (n + 1) * 1 := by
        rw [mul_one]
        exact pow_le_pow_right₀ (by norm_num) n.le_succ
    _ ≤ _ := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.2 h1)

open Classical in
/-- The level of `x`: the number of weights `weight 1, weight 2, …` which are at least `|x|`. -/
private noncomputable def level (x : ℝ) : ℕ := Nat.find (exists_level x)

private lemma le_level_iff {x : ℝ} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m) :
    m ≤ level x ↔ |x| ≤ weight m := by
  classical
  rw [level, Nat.le_find_iff]
  simp only [hx, false_or, not_lt]
  refine ⟨fun h ↦ ?_, fun h j hj ↦ h.trans (weight_anti j.succ_pos hj)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact h k k.lt_succ_self

private lemma measurable_level : Measurable level := by
  classical
  refine measurable_find exists_level fun k ↦ ?_
  exact (measurableSet_singleton (0 : ℝ)).union (measurableSet_lt measurable_const measurable_norm)

/-- The number of shares held over the second period, `16^level`. -/
private noncomputable def shares (x : ℝ) : ℝ := 16 ^ level x

private lemma measurable_shares : Measurable shares :=
  (measurable_from_nat (f := fun n : ℕ ↦ (16 : ℝ) ^ n)).comp measurable_level

/-- Between `16^m` and `16^(m+1)` the tail of the holding is the weight of the level `m + 1`. -/
private lemma uniform_lt_shares {c : ℝ} {m : ℕ} (h1 : 16 ^ m ≤ c) (h2 : c < 16 ^ (m + 1)) :
    uniform.real {x | c < shares x} = weight (m + 1) := by
  have hw := weight_le_one m.succ_pos
  have hw0 := weight_pos m.succ_pos
  have hsub : Icc (-weight (m + 1)) (weight (m + 1)) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (neg_le_neg hw) hw
  have hae : {x | c < shares x} =ᵐ[uniform] Icc (-weight (m + 1)) (weight (m + 1)) := by
    have h0 : ∀ᵐ x ∂uniform, x ≠ 0 :=
      Measure.ae_smul_measure (ae_restrict_of_ae (Measure.ae_ne volume 0)) _
    filter_upwards [h0] with x hx
    rw [mem_Icc, ← abs_le, ← le_level_iff hx m.succ_pos, shares]
    refine ⟨fun h ↦ ?_, fun h ↦ h2.trans_le (pow_le_pow_right₀ (by norm_num) h)⟩
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 16)).1 (h1.trans_lt h)
  rw [measureReal_congr hae, uniform_real hsub, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- A gain of a bet `g(x)` on the sign `s` of the coin has half the probability of the bet. -/
private lemma law_lt_bet {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {s c : ℝ}
    (hs : s = 1 ∨ s = -1) (hc : 0 ≤ c) :
    law.real {ω | c < g ω.1 * (s * ω.2)} = uniform.real {x | c < g x} / 2 := by
  have hcoin : ∀ᵐ y ∂coin, y = 1 ∨ y = -1 := by
    refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _ <;> simp [ae_dirac_eq]
  have hae : {ω : ℝ × ℝ | c < g ω.1 * (s * ω.2)} =ᵐ[law] {x | c < g x} ×ˢ {s} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hcoin] with ω hω
    change c < g ω.1 * (s * ω.2) ↔ c < g ω.1 ∧ ω.2 = s
    have h0 := hg0 ω.1
    rcases hs with rfl | rfl <;> rcases hω with h | h <;> rw [h] <;> norm_num <;>
      linarith
  have hs' : coin.real {s} = 1 / 2 := by
    rcases hs with rfl | rfl <;> norm_num [coin, measureReal_def, Measure.dirac_apply]
  rw [measureReal_congr hae, law, measureReal_prod_prod, hs', mul_one_div]

/-- The terminal wealth of the holding `g(ΔS₁)` over the second period. -/
private def wealth (g : ℝ → ℝ) (ω : ℝ × ℝ) : ℝ := g ω.1 * ω.2

private lemma lossSide_tail {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {y : ℝ}
    (hy : 0 < y) :
    law.real {ω | y < max (-wealth g ω) 0 ^ (1 / 2 : ℝ)} =
      uniform.real {x | y ^ 2 < g x} / 2 := by
  rw [← law_lt_bet hg0 (.inr rfl) (sq_nonneg y)]
  congr 1
  ext ω
  change y < max (-wealth g ω) 0 ^ (1 / 2 : ℝ) ↔ y ^ 2 < g ω.1 * (-1 * ω.2)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos hy.le (le_max_right _ _) two_pos, Real.rpow_two,
    lt_max_iff, or_iff_left (not_lt.2 (sq_nonneg y)), wealth, neg_one_mul, mul_neg]

private lemma gainSide_tail {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {y : ℝ}
    (hy : 0 < y) :
    law.real {ω | y < max (wealth g ω) 0 ^ (1 / 4 : ℝ)} =
      uniform.real {x | y ^ 4 < g x} / 2 := by
  have h4 : (0 : ℝ) ≤ y ^ 4 := by positivity
  rw [← law_lt_bet hg0 (.inl rfl) h4]
  congr 1
  ext ω
  change y < max (wealth g ω) 0 ^ (1 / 4 : ℝ) ↔ y ^ 4 < g ω.1 * (1 * ω.2)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos hy.le (le_max_right _ _) four_pos,
    show y ^ (4 : ℝ) = y ^ 4 from Real.rpow_natCast y 4, lt_max_iff, or_iff_left (not_lt.2 h4),
    wealth, one_mul]

private noncomputable abbrev lossPart (g : ℝ → ℝ) : ℝ≥0∞ :=
  prospectPart law (fun p ↦ p ^ (1 : ℝ)) (fun x ↦ x ^ (1 / 2 : ℝ))
    fun ω ↦ max (-wealth g ω) 0

private noncomputable abbrev gainPart (g : ℝ → ℝ) : ℝ≥0∞ :=
  prospectPart law (fun p ↦ p ^ (1 / 2 : ℝ)) (fun x ↦ x ^ (1 / 4 : ℝ))
    fun ω ↦ max (wealth g ω) 0

/-- **The distorted losses of the strategy are finite**: they are at most
`1 + (3/8) ∑ m^(−3/2)`. -/
private lemma lossPart_shares_lt_top : lossPart shares < ∞ := by
  set F : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (law.real {ω | y < max (-wealth shares ω) 0 ^ (1 / 2 : ℝ)} ^ (1 : ℝ)) with hF
  have hcover : Ioi (0 : ℝ) ⊆ Ioo 0 1 ∪ ⋃ m : ℕ, Ico (4 ^ m) (4 ^ (m + 1)) := by
    intro y (hy : 0 < y)
    rcases lt_or_ge y 1 with h | h
    · exact .inl ⟨hy, h⟩
    · exact .inr (mem_iUnion.2 (exists_nat_pow_near h (by norm_num)))
  have hbase : ∫⁻ y in Ioo (0 : ℝ) 1, F y ≤ 1 := by
    refine (setLIntegral_mono measurable_const fun y _ ↦ ?_).trans_eq
      (by rw [setLIntegral_one, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
    simp only [hF, Real.rpow_one]
    exact ENNReal.ofReal_le_one.2 measureReal_le_one
  have hblock (m : ℕ) : ∫⁻ y in Ico ((4 : ℝ) ^ m) (4 ^ (m + 1)), F y ≤
      ENNReal.ofReal (3 / 8 * (1 / |(m : ℝ) + 1| ^ (3 / 2 : ℝ))) := by
    have h1 : ∀ y ∈ Ico ((4 : ℝ) ^ m) (4 ^ (m + 1)), F y = ENNReal.ofReal (weight (m + 1) / 2) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      have h16 (k : ℕ) : (16 : ℝ) ^ k = (4 ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      simp only [hF, Real.rpow_one, lossSide_tail (g := shares)
        (fun _ ↦ by unfold shares; positivity) hy0]
      rw [uniform_lt_shares (m := m)]
      · rw [h16]
        exact pow_le_pow_left₀ (by positivity) hy.1 2
      · rw [h16]
        exact pow_lt_pow_left₀ hy.2 hy0.le two_ne_zero
    rw [setLIntegral_congr_fun measurableSet_Ico h1, setLIntegral_const, Real.volume_Ico,
      ← ENNReal.ofReal_mul (div_nonneg (weight_pos m.succ_pos).le zero_le_two)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h0 : (0 : ℝ) < m + 1 := by positivity
    have h32 : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) = (m + 1) * √(m + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hs : (0 : ℝ) < √(m + 1) := Real.sqrt_pos.2 h0
    rw [abs_of_pos h0, h32, weight, Nat.cast_add_one, pow_succ]
    field_simp
    ring
  have hsum : Summable fun m : ℕ ↦ (3 / 8 : ℝ) * (1 / |(m : ℝ) + 1| ^ (3 / 2 : ℝ)) :=
    ((Real.summable_one_div_nat_add_rpow 1 _).2 (by norm_num)).mul_left _
  calc lossPart shares = ∫⁻ y in Ioi (0 : ℝ), F y := rfl
    _ ≤ (∫⁻ y in Ioo (0 : ℝ) 1, F y) + ∫⁻ y in ⋃ m : ℕ, Ico ((4 : ℝ) ^ m) (4 ^ (m + 1)), F y :=
        (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
    _ ≤ 1 + ∑' m : ℕ, ENNReal.ofReal (3 / 8 * (1 / |(m : ℝ) + 1| ^ (3 / 2 : ℝ))) :=
        add_le_add hbase ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hblock))
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hsum.tsum_ofReal_lt_top⟩

/-- **The distorted gains dominate the harmonic series**, as far as the holding is not truncated. -/
private lemma sum_le_gainPart {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (n : ℕ)
    (h : ∀ c < (16 : ℝ) ^ n, ∀ x, c < g x ↔ c < shares x) :
    ENNReal.ofReal (1 / 4 * ∑ m ∈ Finset.range n, 1 / ((m : ℝ) + 1)) ≤ gainPart g := by
  rw [Finset.mul_sum]
  set F : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (law.real {ω | y < max (wealth g ω) 0 ^ (1 / 4 : ℝ)} ^ (1 / 2 : ℝ)) with hF
  have h16 (k : ℕ) : (16 : ℝ) ^ k = (2 ^ k) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ Ico ((2 : ℝ) ^ m) (2 ^ (m + 1))) := by
    simpa only [Order.succ_eq_add_one] using
      Monotone.pairwise_disjoint_on_Ico_succ (pow_right_mono₀ (one_le_two : (1 : ℝ) ≤ 2))
  have hblock : ∀ m ∈ Finset.range n, ENNReal.ofReal (1 / 4 * (1 / ((m : ℝ) + 1))) ≤
      ∫⁻ y in Ico ((2 : ℝ) ^ m) (2 ^ (m + 1)), F y := by
    intro m hm
    have h1 : ∀ y ∈ Ico ((2 : ℝ) ^ m) (2 ^ (m + 1)),
        F y = ENNReal.ofReal (√(weight (m + 1) / 2)) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      have hlt : y ^ 4 < 16 ^ (m + 1) := by
        rw [h16]
        exact pow_lt_pow_left₀ hy.2 hy0.le four_ne_zero
      have htop : y ^ 4 < 16 ^ n :=
        hlt.trans_le (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hm))
      simp only [hF, gainSide_tail hg0 hy0, h _ htop, ← Real.sqrt_eq_rpow]
      rw [uniform_lt_shares (m := m) _ hlt]
      rw [h16]
      exact pow_le_pow_left₀ (by positivity) hy.1 4
    have h2 : (2 : ℝ) ^ (m + 1) - 2 ^ m = 2 ^ m := by
      rw [pow_succ]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ico h1, setLIntegral_const, Real.volume_Ico, h2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left m.cast_nonneg
    have hpos : (0 : ℝ) < 1 / 4 * (1 / (m + 1)) / 2 ^ m := by positivity
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m), Real.le_sqrt hpos.le
      (div_nonneg (weight_pos m.succ_pos).le zero_le_two)]
    have hs1 : (1 : ℝ) ≤ √(m + 1) := Real.one_le_sqrt.2 h0
    have hs : √((m : ℝ) + 1) ≤ 2 * (m + 1) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h4 : (4 : ℝ) ^ (m + 1) = 4 * (2 ^ m) ^ 2 := by
      rw [pow_succ', ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have key (A b r : ℝ) (hA : 0 < A) (hb : 0 < b) (hr : 0 < r) :
        (1 / 4 * (1 / A) / b) ^ 2 = (8 * b ^ 2 * (A * (2 * A)))⁻¹ ∧
          (4 * b ^ 2 * (A * r))⁻¹ / 2 = (8 * b ^ 2 * (A * r))⁻¹ := by
      constructor <;> field_simp <;> ring
    obtain ⟨e1, e2'⟩ := key ((m : ℝ) + 1) (2 ^ m) (√((m : ℝ) + 1)) (by positivity) (by positivity)
      (zero_lt_one.trans_le hs1)
    have e2 : weight (m + 1) / 2 = (8 * (2 ^ m) ^ 2 * (((m : ℝ) + 1) * √((m : ℝ) + 1)))⁻¹ := by
      rw [weight, Nat.cast_add_one, h4, e2']
    rw [e1, e2]
    gcongr
  calc ENNReal.ofReal (∑ m ∈ Finset.range n, 1 / 4 * (1 / ((m : ℝ) + 1)))
      = ∑ m ∈ Finset.range n, ENNReal.ofReal (1 / 4 * (1 / ((m : ℝ) + 1))) :=
        ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.range n, ∫⁻ y in Ico ((2 : ℝ) ^ m) (2 ^ (m + 1)), F y :=
        Finset.sum_le_sum hblock
    _ = ∫⁻ y in ⋃ m ∈ Finset.range n, Ico ((2 : ℝ) ^ m) (2 ^ (m + 1)), F y :=
        (lintegral_biUnion_finset (hdisj.set_pairwise _) (fun _ _ ↦ measurableSet_Ico) _).symm
    _ ≤ ∫⁻ y in Ioi (0 : ℝ), F y :=
        lintegral_mono_set <| iUnion₂_subset fun m _ y hy ↦
          lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ m) hy.1
    _ = gainPart g := rfl

private lemma gainPart_shares_eq_top : gainPart shares = ∞ := by
  refine top_unique (le_of_tendsto_of_tendsto'
    (ENNReal.tendsto_ofReal_atTop.comp
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4))) tendsto_const_nhds fun n ↦ ?_)
  exact sum_le_gainPart (g := shares) (fun _ ↦ by unfold shares; positivity) n
    fun _ _ _ ↦ Iff.rfl

/-- Bounded holdings: the values exceed every bound while both sides stay finite. -/
private lemma exists_bounded_gainPart_gt (M : ℕ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ (∃ C, ∀ x, g x ≤ C) ∧
      lossPart g < ∞ ∧ gainPart g < ∞ ∧ lossPart g + M < gainPart g := by
  have hfin := lossPart_shares_lt_top
  obtain ⟨n, hn⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 4)).eventually_gt_atTop ((lossPart shares).toReal + M)).exists
  set g : ℝ → ℝ := fun x ↦ min (shares x) (16 ^ n) with hgdef
  have hg : Measurable g := measurable_shares.min measurable_const
  have hg0 (x) : 0 ≤ g x := le_min (by unfold shares; positivity) (by positivity)
  have hloss : lossPart g ≤ lossPart shares := by
    refine setLIntegral_mono' measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    simp only [Real.rpow_one, lossSide_tail hg0 hy,
      lossSide_tail (g := shares) (fun _ ↦ by unfold shares; positivity) hy]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (measureReal_mono fun x (hx : y ^ 2 < g x) ↦ ?_) zero_le_two)
    exact hx.trans_le (min_le_left _ _)
  have hgain : gainPart g < ∞ := by
    have h : gainPart g ≤ ∫⁻ y in Ioi (0 : ℝ), (Iio ((2 : ℝ) ^ n)).indicator 1 y := by
      refine setLIntegral_mono' measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      by_cases h : y < 2 ^ n
      · rw [indicator_of_mem (mem_Iio.2 h)]
        exact ENNReal.ofReal_le_one.2
          (Real.rpow_le_one measureReal_nonneg measureReal_le_one (by norm_num))
      · have hempty : {x | y ^ 4 < g x} = ∅ := by
          refine eq_empty_of_forall_notMem fun x (hx : y ^ 4 < g x) ↦ ?_
          have h16 : (16 : ℝ) ^ n = (2 ^ n) ^ 4 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          have := (hx.trans_le (min_le_right _ _)).trans_eq h16
          exact h (lt_of_pow_lt_pow_left₀ 4 (by positivity) this)
        have h0 : law.real {ω | y < max (wealth g ω) 0 ^ (1 / 4 : ℝ)} = 0 := by
          rw [gainSide_tail hg0 hy, hempty, measureReal_empty, zero_div]
        change ENNReal.ofReal
          (law.real {ω | y < max (wealth g ω) 0 ^ (1 / 4 : ℝ)} ^ (1 / 2 : ℝ)) ≤ _
        rw [h0, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
        exact zero_le
    refine h.trans_lt ?_
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine ⟨g, hg, hg0, ⟨_, fun x ↦ min_le_right _ _⟩, hloss.trans_lt hfin, hgain, ?_⟩
  refine lt_of_lt_of_le ?_ (sum_le_gainPart hg0 n fun c hc x ↦ by
    simp only [hgdef, lt_min_iff, hc, and_true])
  refine (add_le_add_left hloss _).trans_lt ?_
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_natCast M,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg M.cast_nonneg]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (add_nonneg ENNReal.toReal_nonneg M.cast_nonneg)).2 hn

private lemma noArbitrage_zero :
    HasUniformNoArbitrageStep law field increment 0 (1 / 2) (1 / 4) := by
  intro ξ hξ
  have h0 : field 0 = ⊥ := rfl
  rw [h0] at hξ ⊢
  obtain ⟨c, rfl⟩ : ∃ c, ξ = fun _ ↦ c := by
    refine ⟨ξ 0, funext fun ω ↦ ?_⟩
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hξ (measurableSet_singleton (ξ 0))) with h | h
    · exact absurd (h ▸ rfl : (0 : ℝ × ℝ) ∈ (∅ : Set (ℝ × ℝ))) (notMem_empty _)
    · exact (h ▸ mem_univ ω : ω ∈ ξ ⁻¹' {ξ 0})
  set E : Set (ℝ × ℝ) := {ω | c * increment (0 + 1) ω ≤ -(1 / 2 * |c|)} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le (measurable_fst.const_mul c) measurable_const
  refine ae_of_all _ fun ω ↦ ?_
  rw [condExp_bot]
  change 1 / 4 ≤ ∫ ω, E.indicator 1 ω ∂law
  rw [integral_indicator_one hEm]
  have key (s : Set ℝ) (hs : s ⊆ Icc (-1) 1) (hv : volume.real s = 1 / 2)
      (h : ∀ x ∈ s, c * x ≤ -(1 / 2 * |c|)) : 1 / 4 ≤ law.real E := by
    have h1 : law.real (s ×ˢ univ) = 1 / 4 := by
      rw [law, measureReal_prod_prod, probReal_univ, mul_one, uniform_real hs, hv]
      norm_num
    exact h1 ▸ measureReal_mono fun ω hω ↦ h _ hω.1
  rcases le_total 0 c with hc | hc
  · refine key (Icc (-1) (-(1 / 2))) (Icc_subset_Icc le_rfl (by norm_num))
      (by rw [Real.volume_real_Icc_of_le] <;> norm_num) fun x hx ↦ ?_
    rw [abs_of_nonneg hc]
    nlinarith [hx.2]
  · refine key (Icc (1 / 2) 1) (Icc_subset_Icc (by norm_num) le_rfl)
      (by rw [Real.volume_real_Icc_of_le] <;> norm_num) fun x hx ↦ ?_
    rw [abs_of_nonpos hc]
    nlinarith [hx.1]

private lemma noArbitrage_one : HasUniformNoArbitrageStep law field increment 1 1 (1 / 2) := by
  intro ξ hξ
  have h1 : field 1 = MeasurableSpace.comap Prod.fst inferInstance := rfl
  have hle : field 1 ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := field.le 1
  set E : Set (ℝ × ℝ) := {ω | ξ ω * increment (1 + 1) ω ≤ -(1 * |ξ ω|)} with hE
  have hξm : Measurable ξ := hξ.mono hle le_rfl
  have hEm : MeasurableSet E :=
    measurableSet_le (hξm.mul measurable_snd) ((continuous_abs.measurable.comp hξm).const_mul 1).neg
  have hi : Integrable (E.indicator fun _ ↦ (1 : ℝ)) law := (integrable_const 1).indicator hEm
  have key : ∀ᵐ ω ∂law.trim hle, (1 / 2 : ℝ) ≤
      (law[E.indicator fun _ ↦ (1 : ℝ) | field 1]) ω := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _)
      (integrable_condExp.trim hle stronglyMeasurable_condExp) fun A hA _ ↦ ?_
    rw [← setIntegral_trim hle stronglyMeasurable_const hA,
      ← setIntegral_trim hle stronglyMeasurable_condExp hA, setIntegral_condExp hle hi hA,
      setIntegral_const, setIntegral_indicator hEm, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one]
    obtain ⟨s, hs, rfl⟩ := h1 ▸ hA
    -- `ξ` depends on the first increment only
    have hfac : ∀ x y y', ξ (x, y) = ξ (x, y') := by
      intro x y y'
      obtain ⟨t, -, ht⟩ := h1 ▸ hξ (measurableSet_singleton (ξ (x, y)))
      have h2 : (x, y) ∈ Prod.fst ⁻¹' t := ht ▸ rfl
      have h3 : (x, y') ∈ ξ ⁻¹' {ξ (x, y)} := ht ▸ h2
      exact (mem_singleton_iff.1 h3).symm
    set G : Set (ℝ × ℝ) := Prod.fst ⁻¹' s ∩ E with hG
    have hGm : MeasurableSet G := (measurable_fst hs).inter hEm
    have hsec : ∀ x ∈ s, (2 : ℝ≥0∞)⁻¹ ≤ coin (Prod.mk x ⁻¹' G) := by
      intro x hx
      obtain ⟨z, hz, hzG⟩ : ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ (x, z) ∈ G := by
        rcases le_total 0 (ξ (x, 0)) with h | h
        · refine ⟨-1, .inr rfl, hx, ?_⟩
          change ξ (x, -1) * -1 ≤ -(1 * |ξ (x, -1)|)
          rw [hfac x (-1) 0, abs_of_nonneg h, mul_neg_one, one_mul]
        · refine ⟨1, .inl rfl, hx, ?_⟩
          change ξ (x, 1) * 1 ≤ -(1 * |ξ (x, 1)|)
          rw [hfac x 1 0, abs_of_nonpos h, mul_one, one_mul, neg_neg]
      refine le_trans ?_ (measure_mono (singleton_subset_iff.2 (show z ∈ Prod.mk x ⁻¹' G from hzG)))
      rcases hz with rfl | rfl <;> norm_num [coin, Measure.dirac_apply]
    have hlow : uniform s * 2⁻¹ ≤ law G := by
      rw [law, Measure.prod_apply hGm, mul_comm, ← setLIntegral_const]
      exact (setLIntegral_mono' hs hsec).trans (setLIntegral_le_lintegral _ _)
    have hA' : law (Prod.fst ⁻¹' s) = uniform s := by
      rw [← prod_univ, law, Measure.prod_prod, measure_univ, mul_one]
    have := ENNReal.toReal_mono (measure_ne_top law G) hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
    rw [measureReal_def, hA', one_div]
    exact this
  exact ae_of_ae_trim hle key

private lemma preference : IsPowerBoundedPreference (1 / 4) (1 / 2) (1 / 2) 1
    (fun x ↦ x ^ (1 / 4 : ℝ)) (fun x ↦ x ^ (1 / 2 : ℝ))
    (fun p ↦ p ^ (1 / 2 : ℝ)) (fun p ↦ p ^ (1 : ℝ)) where
  pos := by norm_num
  measurable := ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  utility_nonneg _ hx := ⟨Real.rpow_nonneg hx _, Real.rpow_nonneg hx _⟩
  utility_zero := ⟨Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)⟩
  distortion_mem _ hp :=
    ⟨⟨Real.rpow_nonneg hp.1 _, Real.rpow_le_one hp.1 hp.2 (by norm_num)⟩,
      ⟨Real.rpow_nonneg hp.1 _, Real.rpow_le_one hp.1 hp.2 (by norm_num)⟩⟩
  distortion_zero := ⟨Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)⟩
  distortion_one := ⟨Real.one_rpow _, Real.one_rpow _⟩
  gain_le := ⟨1, one_pos, fun x _ ↦ by linarith⟩
  le_loss := ⟨1, one_pos, fun x _ ↦ by linarith⟩
  wGain_le := ⟨1, one_pos, fun p _ ↦ (one_mul _).ge⟩
  le_wLoss := ⟨1, one_pos, fun p _ ↦ (one_mul _).le⟩

end BehaviouralExample

open BehaviouralExample in
/-- **The necessary conditions on the behavioural parameters are not sufficient on the boundary.**
The utilities `x^(1/4)`, `x^(1/2)` and distortions `p^(1/2)`, `p` are bounded by the powers
`α = 1/4`, `β = 1/2`, `γ = 1/2`, `δ = 1`, so `α < β` and `α / γ = β / δ`. There is a two-date
market with bounded increments and uniform no-arbitrage in which a predictable holding `θ₂` in the
second period (nothing in the first, zero capital, zero benchmark) has finite distorted losses and
infinite distorted gains. Moreover bounded holdings with finite gains and losses have values above
every natural number. -/
theorem exists_prospectPart_gain_eq_top_at_parameter_boundary :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (ℝ × ℝ))) (ΔS : ℕ → ℝ × ℝ → ℝ),
      let uGain : ℝ → ℝ := fun x ↦ x ^ (1 / 4 : ℝ)
      let uLoss : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)
      let wGain : ℝ → ℝ := fun p ↦ p ^ (1 / 2 : ℝ)
      let wLoss : ℝ → ℝ := fun p ↦ p ^ (1 : ℝ)
      (∀ t, Measurable[𝓕 t] (ΔS t)) ∧ (∀ t, ∀ᵐ ω ∂P, |ΔS t ω| ≤ 1) ∧
      HasUniformNoArbitrageStep P 𝓕 ΔS 0 (1 / 2) (1 / 4) ∧
      HasUniformNoArbitrageStep P 𝓕 ΔS 1 1 (1 / 2) ∧
      IsPowerBoundedPreference (1 / 4) (1 / 2) (1 / 2) 1 uGain uLoss wGain wLoss ∧
      (∃ θ : ℝ × ℝ → ℝ, Measurable[𝓕 1] θ ∧
        prospectPart P wLoss uLoss (fun ω ↦ max (-(θ ω * ΔS 2 ω)) 0) < ∞ ∧
        prospectPart P wGain uGain (fun ω ↦ max (θ ω * ΔS 2 ω) 0) = ∞) ∧
      ∀ M : ℕ, ∃ θ : ℝ × ℝ → ℝ, Measurable[𝓕 1] θ ∧ (∃ C, ∀ ω, |θ ω| ≤ C) ∧
        prospectPart P wLoss uLoss (fun ω ↦ max (-(θ ω * ΔS 2 ω)) 0) < ∞ ∧
        prospectPart P wGain uGain (fun ω ↦ max (θ ω * ΔS 2 ω) 0) < ∞ ∧
        prospectPart P wLoss uLoss (fun ω ↦ max (-(θ ω * ΔS 2 ω)) 0) + M <
          prospectPart P wGain uGain (fun ω ↦ max (θ ω * ΔS 2 ω) 0) := by
  have hcoin : ∀ᵐ ω ∂law, |ω.2| ≤ 1 := by
    have h : ∀ᵐ y ∂coin, |y| ≤ 1 := by
      refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _ <;> simp [ae_dirac_eq]
    exact Measure.quasiMeasurePreserving_snd.ae h
  have hunif : ∀ᵐ ω ∂law, |ω.1| ≤ 1 := by
    have h : ∀ᵐ x ∂uniform, |x| ≤ 1 := Measure.ae_smul_measure
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ abs_le.2 ⟨hx.1, hx.2⟩) _
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hmeas (g : ℝ → ℝ) (hg : Measurable g) : Measurable[field 1] fun ω : ℝ × ℝ ↦ g ω.1 :=
    hg.comp (comap_measurable Prod.fst)
  refine ⟨law, inferInstance, field, increment, fun t ↦ ?_, fun t ↦ ?_,
    noArbitrage_zero, noArbitrage_one, preference,
    ⟨fun ω ↦ shares ω.1, hmeas _ measurable_shares, lossPart_shares_lt_top,
      gainPart_shares_eq_top⟩, fun M ↦ ?_⟩
  · rcases t with _ | _ | _ | t
    · exact measurable_const
    · exact comap_measurable Prod.fst
    · exact measurable_snd
    · exact measurable_const
  · rcases t with _ | _ | _ | t
    · exact ae_of_all _ fun _ ↦ by simp [increment]
    · exact hunif
    · exact hcoin
    · exact ae_of_all _ fun _ ↦ by simp [increment]
  · obtain ⟨g, hg, hg0, ⟨C, hC⟩, h1, h2, h3⟩ := exists_bounded_gainPart_gt M
    exact ⟨fun ω ↦ g ω.1, hmeas g hg, ⟨C, fun ω ↦ (abs_of_nonneg (hg0 _)).trans_le (hC _)⟩,
      h1, h2, h3⟩

end MathFinLib
