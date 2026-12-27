/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Martingales.LocalBracket
public import MathFinLib.Probability.Brownian.LevyCharacterization
public import BrownianMotion.Auxiliary.StoppedValue
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# The Dambis–Dubins–Schwarz time change

A continuous local martingale `M` started at `0` whose bracket `A` reaches every level runs at
the speed of its bracket: reading it at the inverse `τ_u = inf{t : A_t ≥ u}` of `A` turns it into
a Brownian motion, and the original process is that Brownian motion read back along `A`,
`M_t = B_{A_t}` (Dambis, Dubins and Schwarz; the reading-at-`τ_u` form is Karatzas–Shreve,
Theorem 3.4.6, and Rogers–Williams V.1.7).

* `bracketInverse A u`: the first time the path of the increasing process `A` reaches the level
  `u`. It is a stopping time, it is monotone in `u`, and wherever `A` reaches `u`, `A` at that
  time is exactly `u`.
* `isConst_of_isLocalBracket_const_on`: a continuous local martingale is almost surely constant
  on any interval on which its bracket is constant.
* `isFilteredPreBrownian_bracketInverse`: `B_u = M_{τ_u}` is a Brownian motion for the
  filtration `u ↦ 𝓕_{τ_u}`, wherever `M` is a continuous local martingale started at `0` whose
  bracket reaches every level.
* `ae_forall_eq_timeChanged`: `M_t = B_{A_t}` for every `t`, almost surely, in the same scope.

The filtration `u ↦ 𝓕_{τ_u}` is `bracketFiltration`. The inverse `τ` jumps over the flat
stretches of `A`; on each of them the bracket is constant, so the flat-stretch lemma keeps `M`
— hence the time-changed process `B` — continuous across the jump. That is why the flat-stretch
lemma is proved before the continuity of `B`.

The proof stands on the library's Lévy characterization (`isFilteredPreBrownian_of_localMartingale`):
`B` is adapted to `𝓕_{τ_u}` by the stopped-value measurability of BrownianMotion, and `B` and
`B² − u` are martingales for `𝓕_{τ_u}` by optional sampling at the stopping times `τ_s ≤ τ_u`
(BrownianMotion's optional sampling, applied after localizing at the exit times of `M`).

## Main definitions

* `MathFinLib.bracketInverse`: the inverse of an increasing process, level by level.
* `MathFinLib.bracketFiltration`: the filtration `u ↦ 𝓕_{τ_u}` read by the inverse.

## Main results

* `MathFinLib.isStoppingTime_bracketInverse`: `τ_u` is a stopping time.
* `MathFinLib.bracketInverse_le_iff`: `{τ_u ≤ t} = {u ≤ A_t}` for a continuous increasing `A`.
* `MathFinLib.apply_bracketInverse_eq`: `A_{τ_u} = u` where `A` reaches the level `u`.
* `MathFinLib.isConst_of_isLocalBracket_const_on`: the flat-stretch lemma.
* `MathFinLib.isFilteredPreBrownian_bracketInverse`, `MathFinLib.isBrownianReal_bracketInverse`:
  the time-changed process is a Brownian motion.
* `MathFinLib.ae_forall_eq_timeChanged`: `M_t = B_{A_t}` for every `t`, almost surely.

## References

* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve], §3.4,
  Theorem 3.4.6
* [L. C. G. Rogers, D. Williams, *Diffusions, Markov Processes and Martingales*, Volume 2]
  [RogersWilliams], V.1.7

## Tags

time change, Dambis-Dubins-Schwarz, local martingale, quadratic variation, Brownian motion,
stopping time, MSC 60G48, MSC 60J65, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

/-! ### The inverse of an increasing process -/

/-- The first time the path of the increasing process `A` reaches the level `u`, `⊤` if it never
does: `τ_u = inf{t : u ≤ A_t}`. -/
noncomputable def bracketInverse (A : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ ⨅ t : ℝ≥0, if (u : ℝ) ≤ A t ω then (t : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0)

/-- A continuous path strictly below `u` at a point stays strictly below `u` on a
right-neighbourhood of that point. -/
private theorem exists_right_nhdbhd_lt (g : ℝ≥0 → ℝ) (hg : Continuous g) (u : ℝ) (i : ℝ≥0)
    (hi : g i < u) : ∃ δ > (0 : ℝ≥0), ∀ s, i ≤ s → s ≤ i + δ → g s < u := by
  have hopen : IsOpen {s : ℝ≥0 | g s < u} := isOpen_lt hg continuous_const
  have hev : ∀ᶠ y : ℝ≥0 in 𝓝 i, g y < u :=
    eventually_of_mem (hopen.mem_nhds hi) fun y hy ↦ hy
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨Real.toNNReal (ε / 2), Real.toNNReal_pos.2 (by linarith), fun s his hiss ↦ hε ?_⟩
  have hcoed : ((Real.toNNReal (ε / 2) : ℝ≥0) : ℝ) = ε / 2 :=
    Real.coe_toNNReal (ε / 2) (by linarith)
  have hle : (↑s : ℝ) ≤ ↑i + ε / 2 := by
    have h2 : (↑s : ℝ) ≤ ↑(i + Real.toNNReal (ε / 2)) := NNReal.coe_le_coe.2 hiss
    rwa [NNReal.coe_add, hcoed] at h2
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 his))]
  exact lt_of_le_of_lt (by linarith : (↑s : ℝ) - ↑i ≤ ε / 2) (half_lt_self hεpos)

/-- A continuous path strictly above `u` at a positive point is strictly above `u` at some
point strictly below it. -/
private theorem exists_below_of_gt (g : ℝ≥0 → ℝ) (hg : Continuous g) (u : ℝ) (i : ℝ≥0)
    (hi : u < g i) (hi0 : 0 < i) : ∃ s, s < i ∧ u < g s := by
  have hopen : IsOpen {s : ℝ≥0 | u < g s} := isOpen_lt continuous_const hg
  have hev : ∀ᶠ y : ℝ≥0 in 𝓝 i, u < g y :=
    eventually_of_mem (hopen.mem_nhds hi) fun y hy ↦ hy
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.1 hev
  have hcoed : ((Real.toNNReal (ε / 2) : ℝ≥0) : ℝ) = ε / 2 :=
    Real.coe_toNNReal (ε / 2) (by linarith)
  set δ : ℝ≥0 := min (Real.toNNReal (ε / 2)) i with hδdef
  have hδpos : 0 < δ := lt_min (Real.toNNReal_pos.2 (by linarith)) hi0
  have hδle : δ ≤ i := min_le_right _ _
  have hslt : i - δ < i := by
    refine NNReal.coe_lt_coe.mp ?_
    rw [NNReal.coe_sub hδle]
    linarith [(by exact_mod_cast hδpos : (0 : ℝ) < (δ : ℝ))]
  refine ⟨i - δ, hslt, hε ?_⟩
  rw [NNReal.dist_eq, abs_sub_comm (↑(i - δ) : ℝ) ↑i,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (le_of_lt hslt))),
    NNReal.coe_sub hδle]
  have hδre : ((δ : ℝ≥0) : ℝ) ≤ ε / 2 :=
    le_trans (NNReal.coe_le_coe.2 (min_le_left _ _)) (by rw [hcoed])
  linarith [NNReal.coe_nonneg δ, hεpos, hδre]

/-- On the path `ω`, the first time the increasing continuous path of `A` reaches `u` is at most
`i` exactly when `A_i` has reached `u`. -/
theorem bracketInverse_le_iff (hcont : ∀ ω, Continuous (A · ω)) (hmono : ∀ ω, Monotone (A · ω))
    (u i : ℝ≥0) (ω : Ω) : bracketInverse A u ω ≤ (i : WithTop ℝ≥0) ↔ u ≤ A i ω := by
  constructor
  · intro h
    by_contra hcon
    have hlt : A i ω < u := not_le.1 hcon
    obtain ⟨δ, hδpos, hδ⟩ := exists_right_nhdbhd_lt (A · ω) (hcont ω) u i hlt
    have hterm : ∀ t : ℝ≥0, ((i + δ : ℝ≥0) : WithTop ℝ≥0) ≤
        (if u ≤ A t ω then (t : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0)) := by
      intro t
      by_cases ht : u ≤ A t ω
      · simp [ht]
        rcases le_or_gt (i + δ) t with hge | hltt
        · exact WithTop.coe_le_coe.2 hge
        · have hlt2 : A t ω < u := by
            rcases le_or_gt t i with h2 | h2
            · exact lt_of_le_of_lt (hmono ω h2) hlt
            · exact hδ t (le_of_lt h2) (le_of_lt (by exact_mod_cast hltt))
          exact absurd ht (not_le.2 hlt2)
      · simp [ht]
    have hge : ((i + δ : ℝ≥0) : WithTop ℝ≥0) ≤ bracketInverse A u ω :=
      le_iInf_iff.2 fun t ↦ hterm t
    exact absurd h (not_le.2 (lt_of_lt_of_le (WithTop.coe_lt_coe.2
      (lt_add_of_pos_right i hδpos)) hge))
  · intro h
    exact le_trans (iInf_le _ i) (le_of_eq (ite_eq_left h))

/-- The inverse of an increasing process is monotone in the level. -/
theorem bracketInverse_mono (ω : Ω) :
    Monotone fun u : ℝ≥0 ↦ bracketInverse A u ω := by
  intro u v huv
  refine le_iInf_iff.2 fun t ↦ ?_
  by_cases ht : v ≤ A t ω
  · have hu : u ≤ A t ω := le_trans huv ht
    exact le_trans (le_trans (iInf_le _ t) (le_of_eq (ite_eq_left hu)))
      (le_of_eq (ite_eq_left ht).symm)
  · rw [ite_eq_right ht]
    exact le_top

/-- The inverse of an adapted continuous increasing process is a stopping time. -/
theorem isStoppingTime_bracketInverse (hcont : ∀ ω, Continuous (A · ω))
    (hmono : ∀ ω, Monotone (A · ω)) (hA : ∀ t, StronglyMeasurable[𝓕 t] (A t)) (u : ℝ≥0) :
    IsStoppingTime 𝓕 (bracketInverse A u) := by
  intro i
  have hset : {ω | bracketInverse A u ω ≤ (i : WithTop ℝ≥0)} = {ω | u ≤ A i ω} :=
    Set.ext fun ω ↦ bracketInverse_le_iff hcont hmono u i ω
  rw [hset]
  exact (hA i).measurable (isClosed_Ici.measurableSet)

/-- Below the inverse time, the path of `A` is strictly below the level. -/
theorem lt_bracketInverse_iff (hcont : ∀ ω, Continuous (A · ω)) (hmono : ∀ ω, Monotone (A · ω))
    (u : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    ((t : WithTop ℝ≥0) < bracketInverse A u ω) ↔ ∀ s, s ≤ t → A s ω < u := by
  constructor
  · intro h s hs
    by_contra hcon
    have hu : u ≤ A s ω := not_lt.1 hcon
    exact absurd h (not_lt.2 (le_trans (le_trans (iInf_le _ s) (le_of_eq (ite_eq_left hu)))
      (WithTop.coe_le_coe.2 hs)))
  · intro h
    by_contra hcon
    exact absurd ((bracketInverse_le_iff hcont hmono u t ω).1 (not_lt.1 hcon))
      (not_le.2 (h t (le_refl t)))

/-- The inverse time is finite wherever the path reaches the level. -/
theorem bracketInverse_lt_top_of_reaches (hcont : ∀ ω, Continuous (A · ω))
    (hmono : ∀ ω, Monotone (A · ω)) (u : ℝ≥0) (ω : Ω) (hu : ∃ s, u ≤ A s ω) :
    bracketInverse A u ω ≠ ⊤ := by
  obtain ⟨s, hs⟩ := hu
  intro htop
  have h1 := (bracketInverse_le_iff hcont hmono u s ω).2 hs
  rw [htop] at h1
  exact absurd h1 (fun h' ↦ lt_irrefl (⊤ : WithTop ℝ≥0)
    (lt_of_le_of_lt h' (WithTop.coe_lt_top s)))

/-- The inverse time is below `c` only if some reaching time is below `c`. -/
theorem exists_lt_of_bracketInverse_lt (u c : ℝ≥0) (ω : Ω)
    (hc : bracketInverse A u ω < (c : WithTop ℝ≥0)) :
    ∃ s : ℝ≥0, u ≤ A s ω ∧ (s : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by
  by_contra hall
  refine absurd hc (not_lt.2 (le_iInf_iff.2 fun t ↦ ?_))
  by_cases ht : u ≤ A t ω
  · rw [ite_eq_left ht]
    exact not_lt.1 fun h' ↦ hall ⟨t, ht, h'⟩
  · rw [ite_eq_right ht]
    exact le_top

/-- Wherever the increasing continuous path of `A` reaches the level `u`, its value at the
inverse time is exactly `u`. -/
theorem apply_bracketInverse_eq (hcont : ∀ ω, Continuous (A · ω)) (hmono : ∀ ω, Monotone (A · ω))
    (hzero : ∀ ω, A 0 ω = 0) (u : ℝ≥0) (ω : Ω) (hu : ∃ s, u ≤ A s ω) :
    A (bracketInverse A u ω).untopA ω = u := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, bracketInverse A u ω = (τ : WithTop ℝ≥0) := by
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1
      (bracketInverse_lt_top_of_reaches hcont hmono u ω hu)
    exact ⟨y, hy.symm⟩
  have hτcoe := hτ.symm
  rw [hτ]
  have hcoerfl : ((τ : WithTop ℝ≥0)).untopA = τ := rfl
  rw [hcoerfl]
  have hcoeq : (τ : WithTop ℝ≥0) = bracketInverse A u ω := hτcoe
  have hSmono : ∀ t : ℝ≥0, u ≤ A t ω → bracketInverse A u ω ≤ (t : WithTop ℝ≥0) := fun t ht ↦
    le_trans (iInf_le _ t) (le_of_eq (ite_eq_left ht))
  have hge : u ≤ A τ ω := by
    by_contra hcon
    have hlt : A τ ω < u := not_le.1 hcon
    obtain ⟨δ, hδpos, hδ⟩ := exists_right_nhdbhd_lt (A · ω) (hcont ω) u τ hlt
    have hbinf : bracketInverse A u ω < ((τ + δ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← hcoeq]
      exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right τ hδpos)
    obtain ⟨t, huAt, htlt⟩ := exists_lt_of_bracketInverse_lt u (τ + δ) ω hbinf
    have htle : τ ≤ t := WithTop.coe_le_coe.1 (by rw [hcoeq]; exact hSmono t huAt)
    exact absurd huAt (not_le.2 (hδ t htle (le_of_lt (WithTop.coe_lt_coe.1 htlt))))
  have hle : A τ ω ≤ u := by
    by_contra hcon
    have hlt : u < A τ ω := not_le.1 hcon
    rcases eq_zero_or_pos τ with h0 | h0pos
    · rw [h0, hzero ω] at hlt
      exact absurd hlt (not_lt.2 (show (0 : ℝ≥0) ≤ u from zero_le))
    obtain ⟨s', hs'lt, huAs'⟩ := exists_below_of_gt (A · ω) (hcont ω) u τ hlt h0pos
    have hbinf : bracketInverse A u ω ≤ (s' : WithTop ℝ≥0) := hSmono _ (le_of_lt huAs')
    have hcoelt : ((s' : ℝ≥0) : WithTop ℝ≥0) < (τ : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.2 hs'lt
    rw [← hcoeq] at hbinf
    exact lt_irrefl ((τ : WithTop ℝ≥0)) (lt_of_le_of_lt hbinf hcoelt)
  exact le_antisymm hle hge

/-! ### Reading the process along the inverse -/

/-- The local martingale read at the inverse of its bracket: `B_u = M_{τ_u}`. -/
noncomputable def bracketTimeChange (M A : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Ω → ℝ :=
  stoppedValue M (bracketInverse A u)

/-- On a path where the increasing continuous `A` is strictly increasing, the inverse time of a
level reached at `t` is `t` itself. -/
theorem bracketInverse_apply_self (hcont : ∀ ω, Continuous (A · ω))
    (hmono : ∀ ω, Monotone (A · ω)) (hstrict : ∀ ω, ∀ s t, s < t → A s ω < A t ω)
    (t u : ℝ≥0) (ω : Ω) (hu : (u : ℝ) = A t ω) :
    bracketInverse A u ω = (t : WithTop ℝ≥0) := by
  have hle : bracketInverse A u ω ≤ (t : WithTop ℝ≥0) :=
    (bracketInverse_le_iff hcont hmono u t ω).2 hu.le
  refine le_antisymm hle ?_
  by_contra hcon
  have hlt : bracketInverse A u ω < (t : WithTop ℝ≥0) := not_le.mp hcon
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_bracketInverse_lt u t ω hlt
  have hs' : (u : ℝ) ≤ A s ω := hs
  rw [hu] at hs'
  exact absurd hs' (not_le.2 (hstrict ω s t (WithTop.coe_lt_coe.1 hslt)))

/-- The inverse time change, read in `ℝ≥0`, has continuous paths wherever the bracket is
continuous, strictly increasing, and reaches every level. -/
theorem continuous_bracketInverse_untopA (ω : Ω) (hcont : ∀ ω, Continuous (A · ω))
    (hmono : ∀ ω, Monotone (A · ω)) (hstrict : ∀ ω, ∀ s t, s < t → A s ω < A t ω)
    (hzero : ∀ ω, A 0 ω = 0) (hreach : ∀ u : ℝ≥0, ∃ s, u ≤ A s ω) :
    Continuous fun u : ℝ≥0 ↦ (bracketInverse A u ω).untopA := by
  refine Metric.continuous_iff.2 fun u ↦ ?_
  intro ε hεpos
  obtain ⟨ε₂, hε₂coe, hε₂pos⟩ : ∃ ε₂ : ℝ≥0, (ε₂ : ℝ) = ε / 2 ∧ 0 < ε₂ :=
    ⟨Real.toNNReal (ε / 2), Real.coe_toNNReal (ε / 2) (by linarith),
      Real.toNNReal_pos.2 (by linarith)⟩
  set τ := (bracketInverse A u ω).untopA with hτdef
  have hAτ : A τ ω = u := apply_bracketInverse_eq hcont hmono hzero u ω (hreach u)
  have hup : u < A (τ + ε₂) ω := by
    rw [← hAτ]
    exact hstrict ω τ (τ + ε₂) (lt_add_of_pos_right τ hε₂pos)
  have hle₁ : ∀ u' : ℝ≥0, (u' : ℝ) < A (τ + ε₂) ω →
      (bracketInverse A u' ω).untopA ≤ τ + ε₂ := by
    intro u' hu'lt
    by_contra hcon
    have hgt : τ + ε₂ < (bracketInverse A u' ω).untopA := lt_of_not_ge hcon
    have hA1 : A (τ + ε₂) ω ≤ A (bracketInverse A u' ω).untopA ω :=
      hmono ω (WithTop.coe_le_coe.1 (le_of_lt (WithTop.coe_lt_coe.2 hgt)))
    rw [apply_bracketInverse_eq hcont hmono hzero u' ω (hreach u')] at hA1
    exact absurd hu'lt (not_lt.2 hA1)
  rcases eq_zero_or_pos τ with h0 | h0pos
  · rw [h0] at hle₁ hAτ
    simp only [zero_add] at hle₁
    have hu0 : (u : ℝ) = 0 := by rw [← hAτ, hzero ω]
    have hAe : A 0 ω < A ε₂ ω := hstrict ω 0 ε₂ hε₂pos
    have hAepos : (0 : ℝ) < A ε₂ ω := by
      rw [hzero ω] at hAe; exact hAe
    refine ⟨Real.toNNReal ((A ε₂ ω : ℝ) / 2), Real.toNNReal_pos.2 (by linarith [hAepos]),
      fun u' hu' ↦ ?_⟩
    have hδcoe : (((Real.toNNReal ((A ε₂ ω : ℝ) / 2)) : ℝ≥0) : ℝ) = (A ε₂ ω : ℝ) / 2 :=
      Real.coe_toNNReal _ (by linarith [hAepos])
    have h2 := hu'
    rw [NNReal.dist_eq, hu0, sub_zero, abs_of_nonneg (NNReal.coe_nonneg u'), hδcoe] at h2
    have hdist : (u' : ℝ) < A ε₂ ω := by linarith
    have h1 := hle₁ u' hdist
    have hτub : ((bracketInverse A u' ω).untopA : ℝ) ≤ (ε₂ : ℝ) :=
      NNReal.coe_le_coe.mpr h1
    have hτlt : ((bracketInverse A u' ω).untopA : ℝ) < ε := by linarith [hε₂coe]
    rw [h0, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _)]
    linarith [hτlt, NNReal.coe_nonneg (bracketInverse A u' ω).untopA]
  · have hAu : (u : ℝ) = A τ ω := by rw [hAτ]
    set t₀ : ℝ≥0 := ⟨max ((τ : ℝ) - (ε₂ : ℝ)) 0, le_max_right _ _⟩ with ht₀def
    have ht₀coe : ((t₀ : ℝ≥0) : ℝ) = max ((τ : ℝ) - (ε₂ : ℝ)) 0 := rfl
    have ht₀lt : ((t₀ : ℝ≥0) : ℝ) < (τ : ℝ) := by
      rw [ht₀coe]
      refine max_lt (by linarith [hε₂coe, NNReal.coe_nonneg τ]) ?_
      exact_mod_cast h0pos
    have hA₀lt : A t₀ ω < u := by rw [← hAτ]; exact hstrict ω t₀ τ ht₀lt
    have hle₂ : ∀ u' : ℝ≥0, (A t₀ ω : ℝ) ≤ (u' : ℝ) →
        t₀ ≤ (bracketInverse A u' ω).untopA := by
      intro u' hu'ge
      by_contra hcon
      have hlt2 : (bracketInverse A u' ω).untopA < t₀ := not_le.mp hcon
      have hA2 : A (bracketInverse A u' ω).untopA ω < A t₀ ω :=
        hstrict ω _ _ hlt2
      rw [apply_bracketInverse_eq hcont hmono hzero u' ω (hreach u')] at hA2
      exact absurd hA2 (not_lt.2 hu'ge)
    refine ⟨Real.toNNReal (min ((A (τ + ε₂) ω : ℝ) - ↑u) (↑u - A t₀ ω) / 2),
      Real.toNNReal_pos.2 (by
        refine div_pos (lt_min (by linarith [hup]) (sub_pos.2 hA₀lt)) two_pos),
      fun u' hu' ↦ ?_⟩
    have hδpos2 : (0 : ℝ) < min ((A (τ + ε₂) ω : ℝ) - ↑u) (↑u - A t₀ ω) / 2 :=
      div_pos (lt_min (by linarith [hup]) (sub_pos.2 hA₀lt)) two_pos
    have hδcoe : (((Real.toNNReal (min ((A (τ + ε₂) ω : ℝ) - ↑u)
        (↑u - A t₀ ω) / 2)) : ℝ≥0) : ℝ)
        = min ((A (τ + ε₂) ω : ℝ) - ↑u) (↑u - A t₀ ω) / 2 :=
      Real.coe_toNNReal _ hδpos2.le
    have h2 := hu'
    rw [NNReal.dist_eq, hδcoe] at h2
    obtain ⟨h3, h4⟩ := abs_lt.mp h2
    have hup' : (u' : ℝ) < A (τ + ε₂) ω := by
      have h5 : (u' : ℝ) < ↑u + ((A (τ + ε₂) ω : ℝ) - ↑u) := by
        linarith [h3, min_le_left ((A (τ + ε₂) ω : ℝ) - ↑u) (↑u - A t₀ ω)]
      linarith
    have hstep1 := hle₁ u' hup'
    have hlo' : (A t₀ ω : ℝ) ≤ (u' : ℝ) := by
      have h5 : ↑u - (↑u - A t₀ ω) ≤ (u' : ℝ) := by
        linarith [h3, min_le_right ((A (τ + ε₂) ω : ℝ) - ↑u) (↑u - A t₀ ω), hA₀lt]
      linarith
    have hstep2 := hle₂ u' hlo'
    have hb1 : ((bracketInverse A u' ω).untopA : ℝ) < (τ : ℝ) + ε := by
      have h7 : ((bracketInverse A u' ω).untopA : ℝ) ≤ ((τ + ε₂ : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr hstep1
      rw [NNReal.coe_add] at h7
      linarith [h7, hε₂coe]
    have hb2 : (τ : ℝ) - ε < ((bracketInverse A u' ω).untopA : ℝ) := by
      have h8 : ((t₀ : ℝ≥0) : ℝ) ≤ ((bracketInverse A u' ω).untopA : ℝ) :=
        NNReal.coe_le_coe.mpr hstep2
      have h9 : ((t₀ : ℝ≥0) : ℝ) ≥ (τ : ℝ) - (ε₂ : ℝ) := by
        rw [ht₀coe]; exact le_max_left _ _
      linarith [h8, h9, hε₂coe]
    rw [NNReal.dist_eq]
    refine abs_lt.mpr ⟨by linarith [hb2], by linarith [hb1]⟩

/-- The time-changed process has continuous paths wherever the bracket is continuous and
strictly increasing, and reaches every level. -/
theorem continuous_bracketTimeChange (ω : Ω) (hcont : ∀ ω, Continuous (M · ω))
    (hAcont : ∀ ω, Continuous (A · ω)) (hmono : ∀ ω, Monotone (A · ω))
    (hstrict : ∀ ω, ∀ s t, s < t → A s ω < A t ω) (hzero : ∀ ω, A 0 ω = 0)
    (hreach : ∀ u : ℝ≥0, ∃ s, u ≤ A s ω) :
    Continuous fun u : ℝ≥0 ↦ bracketTimeChange M A u ω := by
  have h1 : Continuous fun u : ℝ≥0 ↦ (bracketInverse A u ω).untopA :=
    continuous_bracketInverse_untopA ω hAcont hmono hstrict hzero hreach
  have h2 : (fun u : ℝ≥0 ↦ bracketTimeChange M A u ω)
      = fun u : ℝ≥0 ↦ M ((bracketInverse A u ω).untopA) ω := by
    funext u
    rfl
  rw [h2]
  exact (hcont ω).comp h1

/-! ### Optional sampling at unbounded stopping times -/

section Bridge

variable [Approximable 𝓕 P] {X : ℝ≥0 → Ω → ℝ}

/-- **Optional sampling at unbounded stopping times.** For a continuous martingale dominated by
an integrable bound and stopping times `σ ≤ τ` with `τ` finite almost surely, the value at `σ`
is the conditional expectation of the value at `τ` given the stopping-time σ-algebra of `σ`.
Mathlib's optional sampling only covers bounded times; the BrownianMotion package's
approximable-time version still caps one of the two times. The proof caps both, transfers the
bounded identity through dominated convergence on sets of `𝓕_σ`, and concludes by the
characterization of the conditional expectation through set integrals. -/
private theorem condExp_stoppedValue_of_le (hX : Martingale X 𝓕 P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {Y : Ω → ℝ} (hY : Integrable Y P)
    (hK : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ Y ω)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) (hτfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    stoppedValue X σ =ᵐ[P] P[stoppedValue X τ | hσ.measurableSpace] := by
  have hprog : IsStronglyProgressive 𝓕 X :=
    hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (hcont ω).isRightContinuous)
  have hSM (ν : Ω → WithTop ℝ≥0) (hν : IsStoppingTime 𝓕 ν) :
      StronglyMeasurable[hν.measurableSpace] (stoppedValue X ν) :=
    stronglyMeasurable_stoppedValue hprog (fun ω ↦ (hcont ω).isRightContinuous) hν
  have hint (ν : Ω → WithTop ℝ≥0) (hν : IsStoppingTime 𝓕 ν) :
      Integrable (stoppedValue X ν) P := by
    have hdom : ∀ᵐ ω ∂P, ‖stoppedValue X ν ω‖ ≤ ‖Y ω‖ := by
      refine hK.mono fun ω hω ↦ ?_
      exact le_trans (hω _) (le_abs_self _)
    exact hY.mono ((hSM ν hν).mono hν.measurableSpace_le).aestronglyMeasurable hdom
  have hev (ν : Ω → WithTop ℝ≥0) (a : Ω) (ha : ν a ≠ ⊤) : ∀ᶠ n : ℕ in atTop,
      stoppedValue X (fun ω ↦ min (ν ω) ((n : ℝ≥0) : WithTop ℝ≥0)) a = stoppedValue X ν a := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = ν a := WithTop.ne_top_iff_exists.1 ha
    obtain ⟨N, hN⟩ : ∃ N : ℕ, t < (N : ℝ≥0) := exists_nat_gt t
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    simp only [stoppedValue]
    rw [← ht, min_eq_left
      (WithTop.coe_le_coe.2 (le_of_lt (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))))]
  have hσfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤ := by
    filter_upwards [hτfin] with a ha hσtop
    have h2 : (⊤ : WithTop ℝ≥0) ≤ τ a := by rw [← hσtop]; exact hστ a
    exact ha (top_le_iff.mp h2)
  have hτn (n : ℕ) : IsStoppingTime 𝓕 (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) :=
    hτ.min (isStoppingTime_const 𝓕 (n : ℝ≥0))
  have hσn (n : ℕ) : IsStoppingTime 𝓕 (fun ω ↦ min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) :=
    hσ.min (isStoppingTime_const 𝓕 (n : ℝ≥0))
  -- the capped optional sampling identity: X at σ∧n is the conditional expectation of X at
  -- τ∧n given 𝓕_σ (Mathlib's version conditions on 𝓕_σ already)
  have hcap (n : ℕ) : stoppedValue X (fun ω ↦ min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
      P[stoppedValue X (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) | hσ.measurableSpace] := by
    have hmin : ∀ ω, min (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) (σ ω)
        = min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
      intro ω
      rw [min_assoc, min_comm ((n : ℝ≥0) : WithTop ℝ≥0) (σ ω), ← min_assoc,
        min_comm (τ ω) (σ ω), min_eq_left (hστ ω)]
    have hlink : stoppedValue X (fun ω ↦ min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
        stoppedValue X (fun ω ↦ min (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) (σ ω)) :=
      ae_of_all P fun ω ↦
        congrArg (fun g : Ω → WithTop ℝ≥0 ↦ stoppedValue X g ω)
          (funext fun ω' ↦ (hmin ω').symm)
    exact hlink.trans
      (Martingale.stoppedValue_min_ae_eq_condExp' hX (fun ω ↦ (hcont ω).isRightContinuous)
        (hτn n) hσ (fun ω ↦ min_le_right _ _))
  -- set integrals over 𝓕_σ sets agree, by dominated convergence through the caps
  have hset (S : Set Ω) (hS : MeasurableSet[hσ.measurableSpace] S) :
      ∫ ω in S, stoppedValue X σ ω ∂P = ∫ ω in S, stoppedValue X τ ω ∂P := by
    have hSm : MeasurableSet S := hσ.measurableSpace_le _ hS
    have hstep (n : ℕ) : ∫ ω in S,
        stoppedValue X (fun ω ↦ min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P
        = ∫ ω in S, stoppedValue X (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P := by
      rw [setIntegral_congr_ae hSm ((hcap n).mono fun ω hω _ ↦ hω), setIntegral_condExp
        hσ.measurableSpace_le (hint _ (hτn n)) hS]
    have hYS : Integrable Y (P.restrict S) := hY.integrableOn
    have hDσ := tendsto_integral_of_dominated_convergence Y
      (fun n ↦ ((hSM _ (hσn n)).mono (hσn n).measurableSpace_le).aestronglyMeasurable)
      hYS
      (fun n ↦ ae_restrict_of_ae (hK.mono fun ω hω ↦ hω _))
      (ae_restrict_of_ae (hσfin.mono fun a ha ↦ tendsto_nhds_of_eventually_eq (hev σ a ha)))
    have hDτ := tendsto_integral_of_dominated_convergence Y
      (fun n ↦ ((hSM _ (hτn n)).mono (hτn n).measurableSpace_le).aestronglyMeasurable)
      hYS
      (fun n ↦ ae_restrict_of_ae (hK.mono fun ω hω ↦ hω _))
      (ae_restrict_of_ae (hτfin.mono fun a ha ↦ tendsto_nhds_of_eventually_eq (hev τ a ha)))
    have hτTend := hDτ.congr' (Eventually.of_forall fun n ↦ (hstep n).symm)
    exact tendsto_nhds_unique hDσ hτTend
  have : SigmaFinite (P.trim hσ.measurableSpace_le) :=
    (isFiniteMeasure_trim hσ.measurableSpace_le).toSigmaFinite
  exact ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le (hint τ hτ)
    (fun s _ _ ↦ (hint σ hσ).integrableOn) (fun s hs _ ↦ hset s hs)
    ((hSM σ hσ).aestronglyMeasurable)

end Bridge

/-! ### A localization with all bounds exported -/

/-- **A localization with the bounds on the table.** The bracket-localization
`IsLocalBracket.exists_isBracket_stoppedProcess` hides the bound on the bracket behind its
`IsBracket` output; this version stops the pair `(M, A)` at the exit times of `(M, A)` itself
and exports the bound on both stopped factors and on the stopped square-minus-bracket
martingale, which the time-change proof needs as a domination input. -/
private theorem exists_isBracket_bounded (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧
      (∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P) ∧
      (∀ n, Martingale (stoppedProcess (fun t ω ↦ M t ω ^ 2 - A t ω) (ρ n)) 𝓕 P) ∧
      (∀ (n : ℕ) (t : ℝ≥0) (ω : Ω), ‖stoppedProcess M (ρ n) t ω‖ ≤ (n + 1 : ℕ)) ∧
      (∀ (n : ℕ) (t : ℝ≥0) (ω : Ω), ‖stoppedProcess A (ρ n) t ω‖ ≤ (n + 1 : ℕ)) ∧
      (∀ (n : ℕ) (ω : Ω), ⊥ < ρ n ω) ∧
      ∀ (T : ℝ≥0) (ω : Ω), ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ ρ n ω := by
  set Z : ℝ≥0 → Ω → ℝ × ℝ := fun t ω ↦ (M t ω, A t ω)
  have hZ : StronglyAdapted 𝓕 Z := fun t ↦ (had t).prodMk (hA.adapted t)
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω := (hc ω).prodMk (hA.continuous ω)
  have hZ0 (ω : Ω) : Z ⊥ ω = 0 := Prod.ext (h0 ω) (hA.zero ω)
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ hittingAfter Z {x | ((n + 1 : ℕ) : ℝ) ≤ ‖x‖} ⊥ with hρdef
  have hρ (n : ℕ) : IsStoppingTime 𝓕 (ρ n) := hZ.isStoppingTime_hittingAfter_norm hZc _ _
  have hbd (n : ℕ) (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess Z (ρ n) t ω‖ ≤ (n + 1 : ℕ) :=
    norm_stoppedProcess_hittingAfter_le hZc (by rw [hZ0, norm_zero]; exact Nat.cast_nonneg _) t
  have hMb (n : ℕ) (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess M (ρ n) t ω‖ ≤ (n + 1 : ℕ) :=
    (norm_fst_le (stoppedProcess Z (ρ n) t ω)).trans (hbd n t ω)
  have hAb (n : ℕ) (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess A (ρ n) t ω‖ ≤ (n + 1 : ℕ) :=
    (norm_snd_le (stoppedProcess Z (ρ n) t ω)).trans (hbd n t ω)
  have hpos (n : ℕ) (ω : Ω) : ⊥ < ρ n ω := by
    by_contra h
    obtain ⟨s, hs, hst⟩ := (hittingAfter_le_iff_of_isClosed
      (isClosed_le continuous_const continuous_norm) (hZc ω) _ (⊥ : ℝ≥0)).1 (not_lt.1 h)
    rw [le_bot_iff.1 hs.2, mem_ofPred_eq, hZ0, norm_zero] at hst
    exact absurd hst (not_le.2 (Nat.cast_pos.2 n.succ_pos))
  refine ⟨ρ, hρ, fun n ↦ ?_, fun n ↦ ?_, fun n t ω ↦ hMb n t ω,
    fun n t ω ↦ hAb n t ω, fun n ω ↦ hpos n ω, fun T ω ↦ ?_⟩
  · exact martingale_stoppedProcess_of_locally_bounded hM had hc (hρ n) (hpos n)
      fun _ ↦ ⟨_, fun t _ ω ↦ hMb n t ω⟩
  · have hbound : ∀ (t : ℝ≥0) (ω : Ω),
        ‖stoppedProcess (fun t ω ↦ M t ω ^ 2 - A t ω) (ρ n) t ω‖
          ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + (n + 1 : ℕ) := by
      intro t ω
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hAb n t ω))
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMb n t ω) 2
    exact martingale_stoppedProcess_of_locally_bounded hA.localMartingale
      (fun t ↦ ((had t).pow 2).sub (hA.adapted t))
      (fun ω ↦ ((hc ω).pow 2).sub (hA.continuous ω)) (hρ n) (hpos n)
      fun _ ↦ ⟨_, fun t _ ω ↦ hbound t ω⟩
  · have h := (tendsto_hittingAfter_norm_atTop (hZc ω) ⊥).comp (tendsto_add_atTop_nat 1)
    exact (h.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ hn.le

/-! ### The second moment at the inverse of the bracket -/

/-- The path of a stopped process is continuous. -/
private theorem continuous_stoppedProcess_path {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous fun t ↦ stoppedProcess X ρ t ω := by
  simp only [stoppedProcess]
  exact (hc ω).comp (continuous_untopA_min (ρ ω))

/-- The stopped square-minus-bracket martingale has mean zero at the inverse time, so the
second moment of the localized value `M^{ρ_m}` read at `τ_w` is at most `w`: it equals the
A-moment, and `A^{ρ_m}` read at `τ_w` is at most `A_{τ_w} = w`. -/
private theorem stoppedValue_sq_le_of_localization (hA : IsLocalBracket 𝓕 P M A)
    (_hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρstop : ∀ n, IsStoppingTime 𝓕 (ρ n))
    (hpos : ∀ n ω, ⊥ < ρ n ω)
    (hMρ : ∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P)
    (hYρ : ∀ n, Martingale (stoppedProcess (fun t ω ↦ M t ω ^ 2 - A t ω) (ρ n)) 𝓕 P)
    (hMb : ∀ n t ω, ‖stoppedProcess M (ρ n) t ω‖ ≤ (n + 1 : ℕ))
    (hAb : ∀ n t ω, ‖stoppedProcess A (ρ n) t ω‖ ≤ (n + 1 : ℕ))
    (hreach : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∃ s, u ≤ A s ω) (w : ℝ≥0) (m : ℕ) :
    ∫ ω, stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2 ∂P ≤ (w : ℝ) := by
  have hτstop : IsStoppingTime 𝓕 (bracketInverse A w) :=
    isStoppingTime_bracketInverse hA.continuous (fun ω ↦ hA.mono ω) hA.adapted w
  have hτfin : ∀ᵐ ω ∂P, bracketInverse A w ω ≠ ⊤ :=
    hreach.mono fun ω hω ↦ bracketInverse_lt_top_of_reaches hA.continuous
      (fun ω ↦ hA.mono ω) w ω (hω w)
  have hAτw : stoppedValue A (bracketInverse A w) =ᵐ[P] fun _ ↦ (w : ℝ) := by
    filter_upwards [hreach] with ω hω
    simp only [stoppedValue]
    exact apply_bracketInverse_eq hA.continuous (fun ω ↦ hA.mono ω) (fun ω ↦ hA.zero ω)
      w ω (hω w)
  set FX : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω ^ 2 - A t ω with hFX
  have hFXad : StronglyAdapted 𝓕 FX := fun t ↦ ((had t).pow 2).sub (hA.adapted t)
  have hFXc : ∀ ω, Continuous fun t ↦ FX t ω := fun ω ↦ ((hc ω).pow 2).sub (hA.continuous ω)
  have hYbnd (t : ℝ≥0) (ω : Ω) : ‖stoppedProcess FX (ρ m) t ω‖
      ≤ ((m + 1 : ℕ) : ℝ) ^ 2 + (m + 1 : ℕ) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hAb m t ω))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMb m t ω) 2
  have hSAdY : StronglyAdapted 𝓕 (stoppedProcess FX (ρ m)) := by
    have h := hFXad.stoppedProcess_indicator
      (fun ω ↦ (hFXc ω).isCadlag.isRightContinuous) (hρstop m)
    rw [stoppedProcess_indicator_eq (hpos m)] at h
    exact h
  have hprogY : IsStronglyProgressive 𝓕 (stoppedProcess FX (ρ m)) :=
    hSAdY.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (continuous_stoppedProcess_path hFXc (ρ m) ω).isRightContinuous)
  have hprogM : IsStronglyProgressive 𝓕 (stoppedProcess M (ρ m)) :=
    (hMρ m).stronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (continuous_stoppedProcess_path hc (ρ m) ω).isRightContinuous)
  have hprogA : IsStronglyProgressive 𝓕 (stoppedProcess A (ρ m)) := by
    have h := hA.adapted.stoppedProcess_indicator
      (fun ω ↦ (hA.continuous ω).isCadlag.isRightContinuous) (hρstop m)
    rw [stoppedProcess_indicator_eq (hpos m)] at h
    exact h.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (continuous_stoppedProcess_path hA.continuous (ρ m) ω).isRightContinuous)
  have hintY : Integrable (stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w)) P :=
    Integrable.of_bound
      (((stronglyMeasurable_stoppedValue hprogY
        (fun ω ↦ (continuous_stoppedProcess_path hFXc (ρ m) ω).isRightContinuous)
        hτstop).mono hτstop.measurableSpace_le |>.aestronglyMeasurable))
      (((m + 1 : ℕ) : ℝ) ^ 2 + (m + 1 : ℕ)) (ae_of_all P fun ω ↦ by
        simpa only [stoppedValue, stoppedProcess] using hYbnd _ ω)
  -- zero mean at τ_w through the bridge at σ = 0
  have hzero : ∫ ω, stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w) ω ∂P = 0 := by
    set σ0 : Ω → WithTop ℝ≥0 := fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) with hσ0
    have hbr := condExp_stoppedValue_of_le (hYρ m)
      (fun ω ↦ continuous_stoppedProcess_path hFXc (ρ m) ω)
      (integrable_const (((m + 1 : ℕ) : ℝ) ^ 2 + (m + 1 : ℕ)))
      (ae_of_all P fun ω t ↦ hYbnd t ω)
      (isStoppingTime_const 𝓕 (0 : ℝ≥0)) hτstop (fun ω ↦ bot_le) hτfin
    have hY0 : stoppedValue (stoppedProcess FX (ρ m)) σ0 = fun _ ↦ (0 : ℝ) := by
      funext ω
      simp only [stoppedValue, stoppedProcess, hσ0, coe_untopA]
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ m ω := zero_le
      rw [min_eq_left h0le, hFX]
      simp [h0, hA.zero]
    have : SigmaFinite (P.trim (isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace_le) :=
      (isFiniteMeasure_trim _).toSigmaFinite
    have h1 : ∫ ω, stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w) ω ∂P
        = ∫ ω, P[stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w)
            | (isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace] ω ∂P :=
      (integral_condExp (isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace_le).symm
    rw [h1, integral_congr_ae hbr.symm, hY0]
    simp
  have hintM : Integrable (fun ω ↦ stoppedValue (stoppedProcess M (ρ m))
      (bracketInverse A w) ω ^ 2) P :=
    Integrable.of_bound
      (((stronglyMeasurable_stoppedValue hprogM
        (fun ω ↦ (continuous_stoppedProcess_path hc (ρ m) ω).isRightContinuous)
        hτstop).mono hτstop.measurableSpace_le).pow 2 |>.aestronglyMeasurable)
      (((m + 1 : ℕ) : ℝ) ^ 2) (ae_of_all P fun ω ↦ by
        simp only [stoppedValue, stoppedProcess]
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMb m _ ω) 2)
  have hintA : Integrable (fun ω ↦ stoppedValue (stoppedProcess A (ρ m))
      (bracketInverse A w) ω) P :=
    Integrable.of_bound
      (((stronglyMeasurable_stoppedValue hprogA
        (fun ω ↦ (continuous_stoppedProcess_path hA.continuous (ρ m) ω).isRightContinuous)
        hτstop).mono hτstop.measurableSpace_le |>.aestronglyMeasurable))
      (((m + 1 : ℕ) : ℝ)) (ae_of_all P fun ω ↦ by
        simpa only [stoppedValue, stoppedProcess] using hAb m _ ω)
  have hAE : stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w) =ᵐ[P]
      fun ω ↦ stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2
        - stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω :=
    Eventually.of_forall fun ω ↦ by simp only [stoppedValue, stoppedProcess, hFX]
  have hsplit : ∫ ω, stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2 ∂P
      = ∫ ω, stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω ∂P := by
    have h1 : ∫ ω, stoppedValue (stoppedProcess FX (ρ m)) (bracketInverse A w) ω ∂P
        = ∫ ω, (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2
          - stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω) ∂P :=
      integral_congr_ae hAE
    rw [hzero, integral_sub hintM hintA] at h1
    linarith
  have hAle : ∫ ω, stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω ∂P
      ≤ (w : ℝ) := by
    have hpt : stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ≤ᵐ[P]
        stoppedValue A (bracketInverse A w) := by
      filter_upwards [hτfin] with ω hfin
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ≥0, (t₀ : WithTop ℝ≥0) = bracketInverse A w ω :=
        WithTop.ne_top_iff_exists.1 hfin
      have h1 : (min (t₀ : WithTop ℝ≥0) (ρ m ω)).untopA ≤ t₀ :=
        WithTop.coe_le_coe.1 ((coe_untopA_min t₀ (ρ m ω)).trans_le (min_le_left _ _))
      show A ((min (((bracketInverse A w ω).untopA : ℝ≥0) : WithTop ℝ≥0) (ρ m ω)).untopA) ω
        ≤ A (bracketInverse A w ω).untopA ω
      rw [← ht₀, coe_untopA]
      exact (hA.mono ω) h1
    have hintAval : Integrable (stoppedValue A (bracketInverse A w)) P :=
      (integrable_const (w : ℝ)).congr hAτw.symm
    calc ∫ ω, stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω ∂P
        ≤ ∫ ω, stoppedValue A (bracketInverse A w) ω ∂P :=
          integral_mono_ae hintA hintAval hpt
      _ = (w : ℝ) := by
        rw [integral_congr_ae hAτw]
        simp
  calc ∫ ω, stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2 ∂P
      = ∫ ω, stoppedValue (stoppedProcess A (ρ m)) (bracketInverse A w) ω ∂P := hsplit
    _ ≤ (w : ℝ) := hAle


/-- **The second moment at the inverse of the bracket is the level**: for a continuous local
martingale `M` with bracket `A` reaching every level, `∫ (M_{τ_w})² ≤ w` and `M_{τ_w}` is
integrable — Fatou over the localized values, each of whose second moments is at most `w`. -/
private theorem stoppedValue_sq_integrable (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0)
    (hreach : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∃ s, u ≤ A s ω) (w : ℝ≥0) :
    ∫ ω, stoppedValue M (bracketInverse A w) ω ^ 2 ∂P ≤ (w : ℝ) ∧
      Integrable (fun ω ↦ stoppedValue M (bracketInverse A w) ω) P := by
  obtain ⟨ρ, hρstop, hMρ, hYρ, hMb, hAb, hpos, hT⟩ :=
    exists_isBracket_bounded hA hM had hc h0
  have hτstop : IsStoppingTime 𝓕 (bracketInverse A w) :=
    isStoppingTime_bracketInverse hA.continuous (fun ω ↦ hA.mono ω) hA.adapted w
  have hτfin : ∀ᵐ ω ∂P, bracketInverse A w ω ≠ ⊤ :=
    hreach.mono fun ω hω ↦ bracketInverse_lt_top_of_reaches hA.continuous
      (fun ω ↦ hA.mono ω) w ω (hω w)
  have hprogM (m : ℕ) : IsStronglyProgressive 𝓕 (stoppedProcess M (ρ m)) :=
    (hMρ m).stronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (continuous_stoppedProcess_path hc (ρ m) ω).isRightContinuous)
  have hprog0 : IsStronglyProgressive 𝓕 M :=
    had.isStronglyProgressive_of_rightContinuous (fun ω ↦ (hc ω).isRightContinuous)
  have hSM0 : StronglyMeasurable[mΩ]
      (stoppedValue M (bracketInverse A w)) :=
    (stronglyMeasurable_stoppedValue hprog0 (fun ω ↦ (hc ω).isRightContinuous)
      hτstop).mono hτstop.measurableSpace_le
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ stoppedValue (stoppedProcess M (ρ m))
      (bracketInverse A w) ω) atTop (𝓝 (stoppedValue M (bracketInverse A w) ω)) := by
    filter_upwards [hτfin] with ω hfin
    have hTω : ∀ᶠ n in atTop, (((bracketInverse A w ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω :=
      hT _ ω
    have hev : ∀ᶠ n in atTop, stoppedValue (stoppedProcess M (ρ n)) (bracketInverse A w) ω
        = stoppedValue M (bracketInverse A w) ω := by
      refine hTω.mono fun n hn ↦ ?_
      simp only [stoppedValue, stoppedProcess]
      rw [min_eq_left hn, coe_untopA]
    exact tendsto_nhds_of_eventually_eq hev
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2)
      = liminf (fun m : ℕ ↦ ENNReal.ofReal
        (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2)) atTop := by
    filter_upwards [hconv] with ω hconvω
    exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto
      (stoppedValue M (bracketInverse A w) ω)).comp hconvω |>.liminf_eq.symm
  have hSMsq (m : ℕ) : StronglyMeasurable[mΩ] (fun ω ↦
      stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2) :=
    ((stronglyMeasurable_stoppedValue (hprogM m)
      (fun ω ↦ (continuous_stoppedProcess_path hc (ρ m) ω).isRightContinuous)
      hτstop).mono hτstop.measurableSpace_le).pow 2
  have hintM (m : ℕ) : Integrable (fun ω ↦ stoppedValue (stoppedProcess M (ρ m))
      (bracketInverse A w) ω ^ 2) P :=
    Integrable.of_bound (hSMsq m |>.aestronglyMeasurable)
      (((m + 1 : ℕ) : ℝ) ^ 2) (ae_of_all P fun ω ↦ by
        simp only [stoppedValue, stoppedProcess]
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMb m _ ω) 2)
  have hmeas (m : ℕ) : Measurable fun ω ↦
      ENNReal.ofReal (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2) :=
    ENNReal.continuous_ofReal.measurable.comp (hSMsq m).measurable
  have hstep (m : ℕ) : ∫⁻ ω,
      ENNReal.ofReal (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2) ∂P
      ≤ (w : ℝ≥0∞) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hintM m)
      (Eventually.of_forall fun ω ↦ sq_nonneg _)]
    refine le_trans (ENNReal.ofReal_le_ofReal
      (stoppedValue_sq_le_of_localization hA hM had hc h0 hρstop hpos hMρ hYρ hMb hAb hreach
        w m)) ?_
    simp
  have hmain : ∫⁻ ω, ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) ∂P
      ≤ (w : ℝ≥0∞) :=
    calc ∫⁻ ω, ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun m : ℕ ↦ ENNReal.ofReal
            (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2)) atTop ∂P :=
          lintegral_congr_ae hlim
      _ ≤ liminf (fun m : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
            (stoppedValue (stoppedProcess M (ρ m)) (bracketInverse A w) ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le hmeas
      _ ≤ (w : ℝ≥0∞) :=
          liminf_le_of_frequently_le'
            (Eventually.of_forall fun m ↦ hstep m).frequently
  have hmeas0 : Measurable fun ω ↦
      ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) :=
    ENNReal.continuous_ofReal.measurable.comp ((hSM0.pow 2).measurable)
  have hintSq : Integrable (fun ω ↦ stoppedValue M (bracketInverse A w) ω ^ 2) P := by
    refine ⟨(hSM0.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr_ae (Eventually.of_forall fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_eq_self.mpr (sq_nonneg _)])]
    exact lt_of_le_of_lt hmain (show ((w : ℝ≥0) : ℝ≥0∞) < ∞ from ENNReal.coe_lt_top)
  have hint0 : ENNReal.ofReal (∫ ω, stoppedValue M (bracketInverse A w) ω ^ 2 ∂P)
      = ∫⁻ ω, ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hintSq (Eventually.of_forall fun ω ↦ sq_nonneg _)
  have hbound : ∫ ω, stoppedValue M (bracketInverse A w) ω ^ 2 ∂P ≤ (w : ℝ) := by
    have h2 : ENNReal.ofReal (∫ ω, stoppedValue M (bracketInverse A w) ω ^ 2 ∂P)
        ≤ ENNReal.ofReal ((w : ℝ)) := by
      rw [hint0, ENNReal.ofReal_coe_nnreal]
      exact hmain
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
  refine ⟨hbound, ?_⟩
  refine ⟨hSM0.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have habs : ∀ ω : Ω, |stoppedValue M (bracketInverse A w) ω|
      ≤ stoppedValue M (bracketInverse A w) ω ^ 2 + 1 := by
    intro ω
    rcases le_or_gt (1 : ℝ) (abs (stoppedValue M (bracketInverse A w) ω)) with h1 | h1
    · have h2 : |stoppedValue M (bracketInverse A w) ω|
          ≤ |stoppedValue M (bracketInverse A w) ω| * |stoppedValue M (bracketInverse A w) ω| :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      have h3 : abs (stoppedValue M (bracketInverse A w) ω) * abs (stoppedValue M (bracketInverse A w) ω)
          = stoppedValue M (bracketInverse A w) ω ^ 2 := by
        rw [← pow_two, sq_abs]
      rw [h3] at h2
      linarith
    · have h4 := sq_nonneg (stoppedValue M (bracketInverse A w) ω)
      linarith
  have hdom : ∀ ω : Ω, ‖stoppedValue M (bracketInverse A w) ω‖ₑ
      ≤ ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) + 1 := by
    intro ω
    rw [Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |stoppedValue M (bracketInverse A w) ω|
        ≤ ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2 + 1) :=
          ENNReal.ofReal_le_ofReal (habs ω)
      _ = ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) + 1 := by
          rw [ENNReal.ofReal_add (sq_nonneg _) (by norm_num)]
          simp
  have hfin : ∫⁻ ω, ‖stoppedValue M (bracketInverse A w) ω‖ₑ ∂P ≤ (w : ℝ≥0∞) + 1 := by
    calc ∫⁻ ω, ‖stoppedValue M (bracketInverse A w) ω‖ₑ ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) + 1) ∂P :=
          lintegral_mono fun ω ↦ hdom ω
      _ = ∫⁻ ω, ENNReal.ofReal (stoppedValue M (bracketInverse A w) ω ^ 2) ∂P
            + ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_add_left hmeas0 (fun _ ↦ (1 : ℝ≥0∞))
      _ ≤ (w : ℝ≥0∞) + 1 := add_le_add hmain (by
          rw [lintegral_const]
          calc (1 : ℝ≥0∞) * P (univ : Set Ω) = P (univ : Set Ω) := by simp
            _ ≤ 1 := prob_le_one (μ := P))
  exact lt_of_le_of_lt hfin
    (ENNReal.add_lt_top.mpr (⟨(show ((w : ℝ≥0) : ℝ≥0∞) < ∞ from ENNReal.coe_lt_top),
      ENNReal.one_lt_top⟩ : ((w : ℝ≥0) : ℝ≥0∞) < ∞ ∧ (1 : ℝ≥0∞) < ∞))

end MathFinLib
