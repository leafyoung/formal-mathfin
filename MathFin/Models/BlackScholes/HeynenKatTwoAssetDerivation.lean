/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Call
public import MathFin.Models.BlackScholes.PutGreeks
public import MathFin.Models.BlackScholes.GarmanNormalForm
public import MathFin.Models.BlackScholes.HeynenKatTwoAssetBarrier
public import MathFin.Models.BlackScholes.RunningMinimumDrift
public import Mathlib.Probability.Independence.Integration

/-!
# Heynen & Kat's two-asset barrier option at zero correlation, derived

The knock-out price of a two-asset barrier option — an option on asset 1 struck at `X`,
knocked out when asset 2 crosses a barrier `H` — is, at zero correlation, the discounted
expected knock-out payoff. The two drivers are independent: asset 1's terminal driver is a
standard normal and asset 2's driver a Brownian motion independent of it, so the expectation
factors into the one-asset Black–Scholes value of the option on `S¹` times the probability
that asset 2's log-price `m·s + σ₂Bₛ` (drift `m = b₂ − σ₂²/2`) never reaches the log-barrier
`log(H/S₂)` on `[0, T]`. That survival probability is the single-asset reflection formula for
the running minimum of a Brownian motion with drift (`measure_exists_drift_le`), which is
exactly the barrier factor of `HeynenKatTwoAssetBarrier.lean`:

  `𝔼[e^{−rT}(ηS¹_T − ηX)⁺ · 1{no crossing}] = bsV / bsP · (Φ(φe₁) − e^{2m·log(H/S₂)/σ₂²}Φ(φe₃))`

for `η = 1` (call) / `η = -1` (put) and `φ = -1` (down-barrier, `H < S₂`) / `φ = 1`
(up-barrier, `S₂ < H`), and by `heynenKatA_call_rho_zero_eq_bsV` and
`heynenKatA_put_rho_zero_eq_bsP` the product is Heynen and Kat's transcribed knock-out value
`heynenKatA η φ … 0`.

## Main definitions

* `hkSurvivesDown`: the survival event of asset 2, as its measurable carrier: for some grid
  fineness `1/(n+1)`, every rational-grid value of the log-position sits `1/(n+1)` above the
  log-barrier.

## Main results

* `real_measure_hkSurvivesDown_eq`: the survival probability of asset 2 in closed form,
  `Φ((mT − c)/(σ√T)) − e^{2mc/σ²}Φ((c + mT)/(σ√T))` at the down-barrier level `c = log(H/S₂)`;
  `real_measure_hkSurvivesUp_eq`: the same formula at the negated driver, drift and level.
* `heynenKat_downOut_call_price`, `heynenKat_upOut_call_price`, `heynenKat_downOut_put_price`,
  `heynenKat_upOut_put_price`: the four knock-out prices of `heynenKatA` at `ρ = 0` and
  `b₁ = r` are the discounted expected knock-out payoffs.

## Implementation notes

The survival event of the statements is the measurable carrier: the running infimum of the
log-position over the rational grid `{q ∈ ℚ : 0 ≤ q ≤ T}`, expressed as the grid condition
`∃ n, ∀ q, c + 1/(n+1) ≤ grid value at q`. Brownian paths are a.s. continuous
(`IsBrownianReal.cont`), and on a continuous path the grid condition agrees a.e. with the
strict pathwise condition `∀ s ≤ T, m·s + σ·Bₛ > c` (density of the grid for the forward
direction, the compactness minimum of the position for the backward one); the measure
identities pass through that agreement. The up-barrier case reuses the down-barrier machinery
on the negated Brownian motion (`IsBrownianReal.neg`), with negated drift and level.

## References

* [R. Heynen and H. Kat, *Crossing barriers*][HeynenKat1994a]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §7.2.2

## Tags

two-asset barrier option, Heynen–Kat, running minimum, reflection principle, discounted
expected payoff, knock-out barrier, MSC 91G20, MSC 60J65, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFin.Contracts.BlackScholes

/-- The rational grid in `[0, T]`, the index of the survival carrier's probe. -/
abbrev hkGrid (T : ℝ) : Type := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}

instance hkGrid_countable (T : ℝ) : Countable (hkGrid T) := inferInstanceAs
  (Countable {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ T})

/-- A grid point as a time. -/
def hkGridTime {T : ℝ} (q : hkGrid T) : ℝ≥0 := ⟨(q : ℝ), q.2.1⟩

lemma hkGridTime_val {T : ℝ} (q : hkGrid T) : ((hkGridTime q : ℝ≥0) : ℝ) = (q : ℝ) := rfl

lemma hkGridTime_le {T : ℝ} (hT : 0 ≤ T) (q : hkGrid T) :
    hkGridTime q ≤ (⟨T, hT⟩ : ℝ≥0) := NNReal.coe_le_coe.2 q.2.2

/-- The survival carrier of asset 2, on the path space: for some grid fineness `1/(n+1)`, every
rational-grid value of the log-position `m·q + σ·p q` in `[0, T]` sits `1/(n+1)` above the
level `c`. -/
def hkSurvivesDownPath (m σ c T : ℝ) : Set (ℝ≥0 → ℝ) :=
  {p | ∃ n : ℕ, ∀ q : hkGrid T,
    c + 1 / ((n : ℝ) + 1) ≤ m * (q : ℝ) + σ * p (hkGridTime q)}

variable {Ω' : Type*}

/-- **The survival event of asset 2**, as its measurable carrier: for some grid fineness
`1/(n+1)`, every rational-grid value of the log-position `m·s + σ·Bₛ` in `[0, T]` sits
`1/(n+1)` above the level `c`. On a continuous path this agrees a.e. with the strict pathwise
condition `∀ s ≤ T, m·s + σ·Bₛ > c` (the asset never touches the log-barrier `c`). -/
def hkSurvivesDown (B : ℝ≥0 → Ω' → ℝ) (m σ c T : ℝ) : Set Ω' :=
  {ω | ∃ n : ℕ, ∀ q : hkGrid T,
    c + 1 / ((n : ℝ) + 1) ≤ m * (q : ℝ) + σ * B (hkGridTime q) ω}

lemma hkSurvivesDown_eq_path (B : ℝ≥0 → Ω' → ℝ) (m σ c T : ℝ) :
    hkSurvivesDown B m σ c T
      = {ω | (fun s : ℝ≥0 ↦ B s ω) ∈ hkSurvivesDownPath m σ c T} := rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- The survival carrier on the path space is measurable: a countable union over the grid
fineness of countable intersections of measurable events. -/
private lemma measurableSet_hkSurvivesDownPath (m σ c T : ℝ) :
    MeasurableSet (hkSurvivesDownPath m σ c T) := by
  have hstep : ∀ (n : ℕ) (q : hkGrid T),
      Measurable fun p : ℝ≥0 → ℝ ↦ m * (q : ℝ) + σ * p (hkGridTime q) := by
    intro n q; fun_prop
  rw [show hkSurvivesDownPath m σ c T = ⋃ (n : ℕ), ⋂ (q : hkGrid T),
      {p : ℝ≥0 → ℝ | c + 1 / ((n : ℝ) + 1) ≤ m * (q : ℝ) + σ * p (hkGridTime q)} by
    ext p
    simp only [hkSurvivesDownPath, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq]]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun q ↦ ?_
  exact measurableSet_le (by fun_prop : Measurable fun p : ℝ≥0 → ℝ ↦
    (c + 1 / ((n : ℝ) + 1) : ℝ)) (hstep n q)

/-- The survival carrier of asset 2 is measurable. -/
lemma measurableSet_hkSurvivesDown (hBmeas : ∀ t, Measurable (B t)) (m σ c T : ℝ) :
    MeasurableSet (hkSurvivesDown B m σ c T) :=
  MeasurableSet.preimage (measurableSet_hkSurvivesDownPath m σ c T)
    (measurable_pi_iff.2 hBmeas)

/-- A real-valued continuous function on `ℝ≥0` is continuous at a point, stated with real
absolute values. -/
private lemma continuousAt_real_eps {F : ℝ≥0 → ℝ} (hF : Continuous F) (s : ℝ≥0) (r : ℝ)
    (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ≥0, abs ((x : ℝ) - (s : ℝ)) < δ → abs (F x - F s) < r := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1
    (show ContinuousAt F s from hF.continuousAt) r hr
  refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
  have hval : dist (F x) (F s) < r :=
    hδ (by
      rw [(show dist x s = abs ((x : ℝ) - (s : ℝ)) from NNReal.dist_eq x s), abs_lt]
      rw [abs_lt] at hx
      exact hx)
  exact hval

/-- On a continuous path, the grid-carrier condition is the strict pathwise survival
condition: the rational grid is dense in `[0, T]` (forward direction) and the position attains
its minimum on the compact `[0, T]` (backward one). -/
private lemma grid_survival_iff {p : ℝ≥0 → ℝ} (hp : Continuous p) (m σ c T : ℝ) (hT : 0 < T) :
    (∃ n : ℕ, ∀ q : hkGrid T,
        c + 1 / ((n : ℝ) + 1) ≤ m * (q : ℝ) + σ * p (hkGridTime q)) ↔
      ¬ ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * p s ≤ c := by
  have hF : Continuous fun s : ℝ≥0 ↦ m * s + σ * p s := by fun_prop
  constructor
  · rintro ⟨n, hnall⟩ ⟨s, hs, hle⟩
    -- a grid point near `s` has position within `1/(n+1)` of the position at `s`
    obtain ⟨δ, hδpos, hδ⟩ :=
      continuousAt_real_eps hF s (1 / ((n : ℝ) + 1))
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    obtain ⟨q, hq0, hqT, hqabs⟩ :
        ∃ q : ℚ, (0 : ℝ) ≤ q ∧ q ≤ T ∧ abs ((q : ℝ) - (s : ℝ)) < δ := by
      have hsnn : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
      have hscT : (s : ℝ) ≤ T := by exact_mod_cast hs
      have hmaxT : max 0 ((s : ℝ) - δ) < (T : ℝ) := max_lt_iff.2 ⟨hT, by linarith⟩
      have hmaxs : max 0 ((s : ℝ) - δ) < (s : ℝ) + δ := max_lt_iff.2 ⟨by linarith, by linarith⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min_iff.mpr ⟨hmaxT, hmaxs⟩)
      refine ⟨q, ?_, ?_, ?_⟩
      · exact le_trans (le_max_left 0 ((s : ℝ) - δ)) (le_of_lt hq1)
      · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left (T : ℝ) ((s : ℝ) + δ)))
      · have h1 : (s : ℝ) - δ < q := lt_of_le_of_lt (le_max_right 0 ((s : ℝ) - δ)) hq1
        have h2 : q < (s : ℝ) + δ := lt_of_lt_of_le hq2 (min_le_right (T : ℝ) ((s : ℝ) + δ))
        rw [abs_lt]
        constructor <;> linarith
    have hqval : abs (m * ((⟨q, hq0⟩ : ℝ≥0) : ℝ) + σ * p (⟨q, hq0⟩ : ℝ≥0)
        - (m * (s : ℝ) + σ * p s)) < 1 / ((n : ℝ) + 1) :=
      hδ (⟨q, hq0⟩ : ℝ≥0) hqabs
    rw [abs_lt] at hqval
    have hgrid : c + 1 / ((n : ℝ) + 1)
        ≤ m * ((⟨q, hq0⟩ : ℝ≥0) : ℝ) + σ * p (⟨q, hq0⟩ : ℝ≥0) := hnall ⟨q, hq0, hqT⟩
    linarith
  · intro hsurv
    push Not at hsurv
    -- the position attains its minimum `> c` on the compact `[0, T]`; a fineness below the
    -- gap separates every grid value from `c`
    obtain ⟨z, hzK, hzmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (⟨T, hT.le⟩ : ℝ≥0)))
      |>.exists_isMinOn ⟨(⟨T, hT.le⟩ : ℝ≥0),
        Set.mem_Icc.2 ⟨NNReal.coe_le_coe.2 hT.le, le_refl _⟩⟩ hF.continuousOn
    have hzc : c < m * z + σ * p z := hsurv z hzK.2
    have hpos : (0 : ℝ) < m * z + σ * p z - c := by linarith
    have hposX : (0 : ℝ) < 1 / (m * z + σ * p z - c) := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / (m * z + σ * p z - c))
    rw [div_lt_iff₀ hpos] at hn
    refine ⟨n, fun q ↦ ?_⟩
    have hqge : m * z + σ * p z ≤ m * (q : ℝ) + σ * p (hkGridTime q) :=
      isMinOn_iff.mp hzmin (hkGridTime q)
        (Set.mem_Icc.2 ⟨NNReal.coe_le_coe.2 (NNReal.coe_nonneg _), hkGridTime_le hT.le q⟩)
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) < m * z + σ * p z - c := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hX : (0:ℝ) < m * z + σ * p z - c := hpos
      linarith
    linarith

omit [IsProbabilityMeasure P] in
/-- Two sets whose symmetric difference sits in a null set have equal measures: applied to an
event and the complement of a (not necessarily measurable) hit set under an a.e.
membership equivalence. -/
private lemma measure_ae_eq_compl {E hit : Set Ω}
    (hiff : ∀ᵐ ω ∂P, ω ∈ E ↔ ω ∈ hitᶜ) : P hit = P Eᶜ := by
  have hA0 : P {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)} = 0 := ae_iff.1 hiff
  have hincl1 : hit ⊆ Eᶜ ∪ {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)} := by
    intro ω hω
    by_cases hEc : ω ∈ Eᶜ
    · exact Or.inl hEc
    · exact Or.inr (by rw [Set.mem_ofPred_eq]; exact fun hI ↦ (hI.mp (not_not.1 hEc)) hω)
  have hincl2 : Eᶜ ⊆ hit ∪ {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)} := by
    intro ω hω
    by_cases hhit : ω ∈ hit
    · exact Or.inl hhit
    · exact Or.inr (by rw [Set.mem_ofPred_eq]; exact fun hI ↦ hω (hI.mpr hhit))
  refine le_antisymm ?_ ?_
  · calc P hit ≤ P (Eᶜ ∪ {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)}) := measure_mono hincl1
      _ ≤ P Eᶜ + P {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)} :=
          measure_union_le Eᶜ {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)}
      _ = P Eᶜ := by rw [hA0, add_zero]
  · calc P Eᶜ ≤ P (hit ∪ {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)}) := measure_mono hincl2
      _ ≤ P hit + P {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)} :=
          measure_union_le hit {ω | ¬(ω ∈ E ↔ ω ∈ hitᶜ)}
      _ = P hit := by rw [hA0, add_zero]

/-- **The survival probability of asset 2 at a down barrier.** For a Brownian motion `B`, a
log-position `m·s + σ·Bₛ` with `σ > 0`, a level `c < 0` below the start and `T > 0`, the
probability that the position survives on the grid carrier (a.e. the strict pathwise condition
that it never reaches `c` by time `T`) is the reflection formula

  `Φ((mT − c)/(σ√T)) − e^{2mc/σ²}·Φ((c + mT)/(σ√T))`. -/
theorem real_measure_hkSurvivesDown_eq (hB : IsBrownianReal B P) (hBmeas : ∀ t, Measurable (B t))
    {m σ c T : ℝ} (hσ : 0 < σ) (hc : c < 0) (hT : 0 < T) :
    (P (hkSurvivesDown B m σ c T)).toReal
      = Phi ((m * T - c) / (σ * Real.sqrt T))
        - Real.exp (2 * m * c / σ ^ 2) * Phi ((c + m * T) / (σ * Real.sqrt T)) := by
  have hE : MeasurableSet (hkSurvivesDown B m σ c T) := measurableSet_hkSurvivesDown hBmeas m σ c T
  have hhit : P {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}
      = ENNReal.ofReal (Phi ((c - m * T) / (σ * Real.sqrt T))
          + Real.exp (2 * m * c / σ ^ 2) * Phi ((c + m * T) / (σ * Real.sqrt T))) := by
    have h := measure_exists_drift_le (T := (⟨T, hT.le⟩ : ℝ≥0)) (m := m) (b := -c)
      hB hBmeas hσ (by linarith)
      (by
        intro hcon
        exact hT.ne (congrArg Subtype.val hcon).symm)
    simp only [neg_neg] at h
    rw [show Real.exp (-2 * m * -c / σ ^ 2) = Real.exp (2 * m * c / σ ^ 2) by
      congr 1; ring] at h
    exact h
  have hiff : ∀ᵐ ω ∂P,
      ω ∈ hkSurvivesDown B m σ c T ↔
        ω ∈ {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}ᶜ := by
    filter_upwards [hB.cont] with ω hcont
    simp only [hkSurvivesDown, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [← grid_survival_iff hcont m σ c T hT]
  have hdance : P {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}
      = P (hkSurvivesDown B m σ c T)ᶜ := measure_ae_eq_compl hiff
  have hPEle : P (hkSurvivesDown B m σ c T) ≤ (1 : ℝ≥0∞) := by
    calc P (hkSurvivesDown B m σ c T) ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hPEne : P (hkSurvivesDown B m σ c T) ≠ (⊤ : ℝ≥0∞) := by
    refine ne_of_lt (lt_of_le_of_lt hPEle ?_)
    exact ENNReal.one_lt_top
  have hEc : P (hkSurvivesDown B m σ c T)ᶜ = (1 : ℝ≥0∞) - P (hkSurvivesDown B m σ c T) := by
    rw [measure_compl hE hPEne, measure_univ]
  have h1 : (P {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}).toReal
      = 1 - (P (hkSurvivesDown B m σ c T)).toReal := by
    rw [hdance, hEc,
      ENNReal.toReal_sub_of_le (a := (1 : ℝ≥0∞)) (b := P (hkSurvivesDown B m σ c T))
        hPEle (by simp)]
    simp
  have hV0 : 0 ≤ Phi ((c - m * T) / (σ * Real.sqrt T))
      + Real.exp (2 * m * c / σ ^ 2) * Phi ((c + m * T) / (σ * Real.sqrt T)) :=
    add_nonneg (Phi_nonneg _)
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (Phi_nonneg _))
  have h2 : (P {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}).toReal
      = Phi ((c - m * T) / (σ * Real.sqrt T))
        + Real.exp (2 * m * c / σ ^ 2) * Phi ((c + m * T) / (σ * Real.sqrt T)) := by
    rw [hhit, ENNReal.toReal_ofReal hV0]
  calc (P (hkSurvivesDown B m σ c T)).toReal
      = 1 - (P {ω | ∃ s : ℝ≥0, s ≤ (⟨T, hT.le⟩ : ℝ≥0) ∧ m * s + σ * B s ω ≤ c}).toReal := by
        linarith
    _ = 1 - (Phi ((c - m * T) / (σ * Real.sqrt T))
          + Real.exp (2 * m * c / σ ^ 2) * Phi ((c + m * T) / (σ * Real.sqrt T))) := by rw [h2]
    _ = Phi ((m * T - c) / (σ * Real.sqrt T)) - Real.exp (2 * m * c / σ ^ 2)
          * Phi ((c + m * T) / (σ * Real.sqrt T)) := by
        rw [show ((m * T - c) / (σ * Real.sqrt T))
            = -((c - m * T) / (σ * Real.sqrt T)) by ring,
          Phi_neg ((c - m * T) / (σ * Real.sqrt T))]
        ring

/-- **The survival probability of asset 2 at an up barrier.** The same reflection formula at
the negated driver, drift and level:

  `Φ((c − mT)/(σ√T)) − e^{2mc/σ²}·Φ((−c − mT)/(σ√T))` -/
theorem real_measure_hkSurvivesUp_eq (hB : IsBrownianReal B P) (hBmeas : ∀ t, Measurable (B t))
    {m σ c T : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hT : 0 < T) :
    (P (hkSurvivesDown (fun s ω ↦ -B s ω) (-m) σ (-c) T)).toReal
      = Phi ((c - m * T) / (σ * Real.sqrt T))
        - Real.exp (2 * m * c / σ ^ 2) * Phi ((-c - m * T) / (σ * Real.sqrt T)) := by
  have h1 := real_measure_hkSurvivesDown_eq (B := fun s ω ↦ -B s ω) hB.neg
    (fun t ↦ (hBmeas t).neg) (m := -m) (σ := σ) (c := -c) (T := T) hσ (by linarith) hT
  rw [show ((-m) * T - (-c)) = c - m * T from by ring,
    show ((-c) + (-m) * T) = -c - m * T from by ring,
    show (2 * -m * -c) = 2 * m * c from by ring] at h1
  exact h1

variable {W₁ : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- A payoff of asset 1 times the survival indicator of asset 2 integrates to the product of
the two, under the independence of asset 1's driver and asset 2's Brownian driver. -/
private lemma integral_payoff_mul_survival_eq {f : ℝ → ℝ} (hW₁meas : Measurable W₁)
    (hf : Measurable f) (hBmeas : ∀ t, Measurable (B t))
    (hindep : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) P) {m σ c T : ℝ} (V : ℝ)
    (hV : ∫ ω, f (W₁ ω) ∂P = V) :
    ∫ ω, f (W₁ ω) * (hkSurvivesDown B m σ c T).indicator 1 ω ∂P
      = V * (P (hkSurvivesDown B m σ c T)).toReal := by
  have hY : Measurable (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) := measurable_pi_iff.2 hBmeas
  have hpathm : MeasurableSet (hkSurvivesDownPath m σ c T) :=
    measurableSet_hkSurvivesDownPath m σ c T
  have hgi : Measurable fun p : ℝ≥0 → ℝ ↦
      (hkSurvivesDownPath m σ c T).indicator (fun _ : ℝ≥0 → ℝ => (1:ℝ)) p :=
    Measurable.indicator (f := fun _ : ℝ≥0 → ℝ => (1:ℝ)) measurable_const hpathm
  have hfac := hindep.integral_fun_comp_mul_comp hW₁meas.aemeasurable hY.aemeasurable
    hf.aestronglyMeasurable hgi.aestronglyMeasurable
  have hfun : ∀ ω : Ω, (hkSurvivesDownPath m σ c T).indicator
        (fun _ : ℝ≥0 → ℝ => (1:ℝ)) (fun s : ℝ≥0 ↦ B s ω)
      = (hkSurvivesDown B m σ c T).indicator 1 ω := by
    intro ω
    rw [hkSurvivesDown_eq_path]
    by_cases hω : (fun s : ℝ≥0 ↦ B s ω) ∈ hkSurvivesDownPath m σ c T
    · rw [Set.indicator_of_mem hω,
        Set.indicator_of_mem (show ω ∈ {ω' : Ω | (fun s : ℝ≥0 ↦ B s ω')
          ∈ hkSurvivesDownPath m σ c T} from hω)]
      rfl
    · rw [Set.indicator_of_notMem hω,
        Set.indicator_of_notMem (show ω ∉ {ω' : Ω | (fun s : ℝ≥0 ↦ B s ω')
          ∈ hkSurvivesDownPath m σ c T} from hω)]
  simp only [hfun] at hfac
  calc ∫ ω, f (W₁ ω) * (hkSurvivesDown B m σ c T).indicator 1 ω ∂P
      = (∫ ω, f (W₁ ω) ∂P) *
          (∫ ω, (hkSurvivesDown B m σ c T).indicator 1 ω ∂P) := hfac
    _ = V * (P (hkSurvivesDown B m σ c T)).toReal := by
        rw [hV]
        congr 1
        rw [integral_indicator (measurableSet_hkSurvivesDown hBmeas m σ c T)]
        simp [measureReal_def]

/-! ### The four knock-out prices, derived -/

variable {S1 S2 X H T r b2 σ1 σ2 : ℝ}

/-- **The down-and-out call at zero correlation is the discounted expected knock-out payoff.**
For asset 1 driven by a standard normal `W₁` independent of asset 2's Brownian motion `B`, the
mean of the discounted call payoff killed when asset 2's log-position `hkMu b₂ σ₂·s + σ₂·Bₛ`
reaches the log-barrier `log(H/S₂)` equals Heynen and Kat's transcribed down-and-out call
value `heynenKatA 1 (-1) … 0` (the Black–Scholes call `bsV` times the survival factor). -/
theorem heynenKat_downOut_call_price (hW₁meas : Measurable W₁)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hB : IsBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t))
    (hindep : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) P)
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hX : 0 < X) (hH : 0 < H) (hS2H : H < S2)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) :
    ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0
        * (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T).indicator 1 ω ∂P
      = heynenKatA 1 (-1) S1 S2 X H T r r b2 σ1 σ2 0 := by
  have hcall : ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0 ∂P
      = bsV X r σ1 S1 T := by
    simpa only [bsV, neg_mul] using
      bs_call_formula (⟨⟨hS1, hσ1, hT, hW₁⟩, hX⟩ : BSCallHyp P S1 X r σ1 T W₁)
  have hsurv : (P (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T)).toReal
      = Phi (-(hkE1 H S2 b2 σ1 σ2 0 T))
        - barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2)
          * Phi (-(hkE3 H S2 b2 σ1 σ2 0 T)) := by
    rw [show (-(hkE1 H S2 b2 σ1 σ2 0 T))
        = (hkMu b2 σ2 * T - Real.log (H / S2)) / (σ2 * Real.sqrt T) by
          simp only [hkE1]; ring,
      show (-(hkE3 H S2 b2 σ1 σ2 0 T))
        = (Real.log (H / S2) + hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE3, hkE1]; ring,
      show (barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2))
        = Real.exp (2 * hkMu b2 σ2 * Real.log (H / S2) / σ2 ^ 2) by
          simp only [barrierReflection]; ring]
    exact real_measure_hkSurvivesDown_eq hB hBmeas hσ2
      (Real.log_neg (div_pos hH hS2) (by rwa [div_lt_one hS2]))
      hT (m := hkMu b2 σ2) (c := Real.log (H / S2))
  calc ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0
        * (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T).indicator 1 ω ∂P
      = bsV X r σ1 S1 T * (P (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T)).toReal :=
        integral_payoff_mul_survival_eq
          (f := fun x : ℝ ↦ Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T x - X) 0)
          hW₁meas (by unfold bsTerminal; fun_prop) hBmeas hindep (bsV X r σ1 S1 T) hcall
    _ = heynenKatA 1 (-1) S1 S2 X H T r r b2 σ1 σ2 0 := by
        rw [hsurv]
        simpa only [neg_one_mul] using
          (heynenKatA_call_rho_zero_eq_bsV (-1) S1 S2 X H T r b2 σ1 σ2).symm

/-- **The up-and-out call at zero correlation is the discounted expected knock-out payoff.**
Same model and hypotheses with the barrier above the start of asset 2 (`S₂ < H`); the survival
carrier runs on the negated Brownian motion with negated drift and level. -/
theorem heynenKat_upOut_call_price (hW₁meas : Measurable W₁)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hB : IsBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t))
    (hindep : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) P)
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hX : 0 < X) (_hH : 0 < H) (hS2H : S2 < H)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) :
    ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0
        * (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T).indicator 1 ω ∂P
      = heynenKatA 1 1 S1 S2 X H T r r b2 σ1 σ2 0 := by
  have hindep' : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ -B s ω) P :=
    hindep.comp measurable_id measurable_neg
  have hBmeas' : ∀ t, Measurable fun ω ↦ -(B t ω) := fun t ↦ (hBmeas t).neg
  have hcall : ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0 ∂P
      = bsV X r σ1 S1 T := by
    simpa only [bsV, neg_mul] using
      bs_call_formula (⟨⟨hS1, hσ1, hT, hW₁⟩, hX⟩ : BSCallHyp P S1 X r σ1 T W₁)
  have hsurv : (P (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
        (-(Real.log (H / S2))) T)).toReal
      = Phi (hkE1 H S2 b2 σ1 σ2 0 T)
        - barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2)
          * Phi (hkE3 H S2 b2 σ1 σ2 0 T) := by
    rw [show (hkE1 H S2 b2 σ1 σ2 0 T)
        = (Real.log (H / S2) - hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE1]; ring,
      show (hkE3 H S2 b2 σ1 σ2 0 T)
        = (-(Real.log (H / S2)) - hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE3, hkE1]; ring,
      show (barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2))
        = Real.exp (2 * hkMu b2 σ2 * Real.log (H / S2) / σ2 ^ 2) by
          simp only [barrierReflection]; ring]
    exact real_measure_hkSurvivesUp_eq hB hBmeas hσ2
      (Real.log_pos (by rwa [one_lt_div hS2]))
      hT (m := hkMu b2 σ2) (c := Real.log (H / S2))
  calc ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - X) 0
        * (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T).indicator 1 ω ∂P
      = bsV X r σ1 S1 T * (P (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T)).toReal :=
        integral_payoff_mul_survival_eq
          (f := fun x : ℝ ↦ Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T x - X) 0)
          hW₁meas (by unfold bsTerminal; fun_prop) hBmeas' hindep' (bsV X r σ1 S1 T) hcall
    _ = heynenKatA 1 1 S1 S2 X H T r r b2 σ1 σ2 0 := by
        rw [hsurv]
        simpa only [one_mul] using
          (heynenKatA_call_rho_zero_eq_bsV 1 S1 S2 X H T r b2 σ1 σ2).symm

/-- **The down-and-out put at zero correlation is the discounted expected knock-out payoff.**
Same model and hypotheses as `heynenKat_downOut_call_price`; the payoff leg is the Black–Scholes
put `bsP`. -/
theorem heynenKat_downOut_put_price (hW₁meas : Measurable W₁)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hB : IsBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t))
    (hindep : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) P)
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hX : 0 < X) (hH : 0 < H) (hS2H : H < S2)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) :
    ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0
        * (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T).indicator 1 ω ∂P
      = heynenKatA (-1) (-1) S1 S2 X H T r r b2 σ1 σ2 0 := by
  have hput : ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0 ∂P
      = bsP X r σ1 S1 T := by
    simpa only [bsP, neg_mul] using
      bs_put_formula (⟨⟨hS1, hσ1, hT, hW₁⟩, hX⟩ : BSCallHyp P S1 X r σ1 T W₁)
  have hsurv : (P (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T)).toReal
      = Phi (-(hkE1 H S2 b2 σ1 σ2 0 T))
        - barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2)
          * Phi (-(hkE3 H S2 b2 σ1 σ2 0 T)) := by
    rw [show (-(hkE1 H S2 b2 σ1 σ2 0 T))
        = (hkMu b2 σ2 * T - Real.log (H / S2)) / (σ2 * Real.sqrt T) by
          simp only [hkE1]; ring,
      show (-(hkE3 H S2 b2 σ1 σ2 0 T))
        = (Real.log (H / S2) + hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE3, hkE1]; ring,
      show (barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2))
        = Real.exp (2 * hkMu b2 σ2 * Real.log (H / S2) / σ2 ^ 2) by
          simp only [barrierReflection]; ring]
    exact real_measure_hkSurvivesDown_eq hB hBmeas hσ2
      (Real.log_neg (div_pos hH hS2) (by rwa [div_lt_one hS2]))
      hT (m := hkMu b2 σ2) (c := Real.log (H / S2))
  calc ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0
        * (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T).indicator 1 ω ∂P
      = bsP X r σ1 S1 T * (P (hkSurvivesDown B (hkMu b2 σ2) σ2 (Real.log (H / S2)) T)).toReal :=
        integral_payoff_mul_survival_eq
          (f := fun x : ℝ ↦ Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T x) 0)
          hW₁meas (by unfold bsTerminal; fun_prop) hBmeas hindep (bsP X r σ1 S1 T) hput
    _ = heynenKatA (-1) (-1) S1 S2 X H T r r b2 σ1 σ2 0 := by
        rw [hsurv]
        simpa only [neg_one_mul] using
          (heynenKatA_put_rho_zero_eq_bsP (-1) S1 S2 X H T r b2 σ1 σ2).symm

/-- **The up-and-out put at zero correlation is the discounted expected knock-out payoff.**
Same model and hypotheses as `heynenKat_upOut_call_price`; the payoff leg is the Black–Scholes
put `bsP`. -/
theorem heynenKat_upOut_put_price (hW₁meas : Measurable W₁)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hB : IsBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t))
    (hindep : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ B s ω) P)
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hX : 0 < X) (_hH : 0 < H) (hS2H : S2 < H)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) :
    ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0
        * (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T).indicator 1 ω ∂P
      = heynenKatA (-1) 1 S1 S2 X H T r r b2 σ1 σ2 0 := by
  have hindep' : IndepFun W₁ (fun (ω : Ω) (s : ℝ≥0) ↦ -B s ω) P :=
    hindep.comp measurable_id measurable_neg
  have hBmeas' : ∀ t, Measurable fun ω ↦ -(B t ω) := fun t ↦ (hBmeas t).neg
  have hput : ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0 ∂P
      = bsP X r σ1 S1 T := by
    simpa only [bsP, neg_mul] using
      bs_put_formula (⟨⟨hS1, hσ1, hT, hW₁⟩, hX⟩ : BSCallHyp P S1 X r σ1 T W₁)
  have hsurv : (P (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
        (-(Real.log (H / S2))) T)).toReal
      = Phi (hkE1 H S2 b2 σ1 σ2 0 T)
        - barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2)
          * Phi (hkE3 H S2 b2 σ1 σ2 0 T) := by
    rw [show (hkE1 H S2 b2 σ1 σ2 0 T)
        = (Real.log (H / S2) - hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE1]; ring,
      show (hkE3 H S2 b2 σ1 σ2 0 T)
        = (-(Real.log (H / S2)) - hkMu b2 σ2 * T) / (σ2 * Real.sqrt T) by
          simp only [hkE3, hkE1]; ring,
      show (barrierReflection S2 H (hkMu b2 σ2 / σ2 ^ 2))
        = Real.exp (2 * hkMu b2 σ2 * Real.log (H / S2) / σ2 ^ 2) by
          simp only [barrierReflection]; ring]
    exact real_measure_hkSurvivesUp_eq hB hBmeas hσ2
      (Real.log_pos (by rwa [one_lt_div hS2]))
      hT (m := hkMu b2 σ2) (c := Real.log (H / S2))
  calc ∫ ω, Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T (W₁ ω)) 0
        * (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T).indicator 1 ω ∂P
      = bsP X r σ1 S1 T * (P (hkSurvivesDown (fun s ω ↦ -B s ω) (-(hkMu b2 σ2)) σ2
            (-(Real.log (H / S2))) T)).toReal :=
        integral_payoff_mul_survival_eq
          (f := fun x : ℝ ↦ Real.exp (-(r * T)) * max (X - bsTerminal S1 r σ1 T x) 0)
          hW₁meas (by unfold bsTerminal; fun_prop) hBmeas' hindep' (bsP X r σ1 S1 T) hput
    _ = heynenKatA (-1) 1 S1 S2 X H T r r b2 σ1 σ2 0 := by
        rw [hsurv]
        simpa only [one_mul] using
          (heynenKatA_put_rho_zero_eq_bsP 1 S1 S2 X H T r b2 σ1 σ2).symm

end MathFin
