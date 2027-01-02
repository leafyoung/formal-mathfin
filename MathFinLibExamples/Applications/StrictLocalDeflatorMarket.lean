/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A continuous strict local deflator without an equivalent pricing law

Run Brownian motion on the clock `t / (1 - t)` and stop it on first reaching `1 - c`.
The deflator is one minus this process, and the stock is its reciprocal in units of cash.
To localize, cut off the Brownian clock at `n + 1` only on paths that have not yet hit
by then. On all other paths the lower barrier has already frozen the deflator, so the
localizing time can be infinity. Each stopped deflator is a martingale by optional stopping
at the bounded Brownian times; no convergence theorem at the compressed endpoint is needed.

## Main results

* `isClockDeflator_deflator_allDates`: one process deflates admissible wealth on all horizons.
* `twoDateLogOptimum_without_pricing_law`: a single holding finances optimal log withdrawals
  across two clock dates without an equivalent local pricing law.
* `stock_isIntegrator`: the reciprocal stock admits the semimartingale integral.
* `not_nonempty_localMartingaleLaws`: no equivalent probability prices the bounded stock.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.7–2.8 (usual augmentation, stopping and first passage).

## Tags

strict local martingale, martingale deflator, equivalent pricing law, time change,
JEL G13, MSC 91G20, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.Examples.StrictLocalDeflatorMarket

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open MathFinLib.BlackScholes.AmericanPut.Stopping
open scoped NNReal ENNReal

/-- The canonical Brownian sample space. -/
abbrev Ω := ℝ≥0 → ℝ

noncomputable local instance : MeasurableSpace Ω := completedMeasurableSpace gaussianLimit

/-- The completed Brownian probability. -/
noncomputable abbrev law : Measure Ω := completedMeasure gaussianLimit

/-- The Brownian time corresponding to market time `t < 1`. -/
noncomputable def speed (t : ℝ≥0) : ℝ≥0 := t / (1 - t)

private noncomputable def compress (u : ℝ≥0) : ℝ≥0 := u / (1 + u)

private theorem compress_lt_one (u : ℝ≥0) : compress u < 1 := by
  exact (div_lt_one₀ (by positivity : 0 < 1 + u)).2 (by simp)

private theorem compress_strictMono : StrictMono compress := by
  intro a b hab
  have h : (a : ℝ) < b := hab
  change a / (1 + a) < b / (1 + b)
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem speed_strictMonoOn : StrictMonoOn speed (Iio 1) := by
  intro a ha b hb hab
  have ha' : (a : ℝ) < 1 := ha
  have hb' : (b : ℝ) < 1 := hb
  have h : (a : ℝ) < b := hab
  change a / (1 - a) < b / (1 - b)
  rw [← NNReal.coe_lt_coe]
  push_cast [NNReal.coe_sub ha.le, NNReal.coe_sub hb.le]
  rw [div_lt_div_iff₀ (sub_pos.mpr ha') (sub_pos.mpr hb')]
  nlinarith

private theorem speed_compress (u : ℝ≥0) : speed (compress u) = u := by
  rw [← NNReal.coe_inj]
  rw [speed, NNReal.coe_div, NNReal.coe_sub (compress_lt_one u).le]
  simp only [compress, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add]
  have h : (0 : ℝ) < 1 + u := by positivity
  have hd : 1 - (u : ℝ) / (1 + u) = 1 / (1 + u) := by field_simp; ring
  rw [hd]
  field_simp

private theorem compress_speed {t : ℝ≥0} (ht : t < 1) : compress (speed t) = t :=
  speed_strictMonoOn.injOn (compress_lt_one _) ht (speed_compress _)

private theorem continuousAt_speed {t : ℝ≥0} (ht : t < 1) : ContinuousAt speed t :=
  continuousAt_id.div (continuous_const.sub continuous_id).continuousAt
    (tsub_pos_of_lt ht).ne'

/-- The accelerating clock, with time one and beyond identified with infinite Brownian time. -/
noncomputable def clock (t : ℝ≥0) : WithTop ℝ≥0 :=
  if t < 1 then speed t else ⊤

/-- The clock preserves the order of market times. -/
theorem clock_mono : Monotone clock := by
  intro s t hst
  by_cases ht : t < 1
  · rw [clock, clock, ite_eq_left (hst.trans_lt ht), ite_eq_left ht, WithTop.coe_le_coe]
    exact speed_strictMonoOn.monotoneOn (hst.trans_lt ht) ht hst
  · simp [clock, ht]

/-- The usual Brownian filtration with the full ambient σ-algebra at infinity. -/
noncomputable def terminalFiltration :
    Filtration (WithTop ℝ≥0) (completedMeasurableSpace gaussianLimit) where
  seq t := if t = ⊤ then completedMeasurableSpace gaussianLimit else brownianUsualFiltration t.untopA
  mono' := by
    intro s t hst
    by_cases ht : t = ⊤
    · simpa [ht] using (show (if s = ⊤ then completedMeasurableSpace gaussianLimit else
          brownianUsualFiltration s.untopA) ≤ completedMeasurableSpace gaussianLimit from by
        split_ifs; exacts [le_rfl, brownianUsualFiltration.le _])
    · simp only [ht, ne_top_of_le_ne_top ht hst, ite_false]
      exact brownianUsualFiltration.mono (WithTop.untopA_mono ht hst)
  le' t := by split_ifs; exacts [le_rfl, brownianUsualFiltration.le _]

/-- Before time one, the usual Brownian filtration on the accelerated clock; at and after
one it contains all ambient information. -/
noncomputable def filtration : Filtration ℝ≥0 (completedMeasurableSpace gaussianLimit) :=
  terminalFiltration.indexComap clock_mono

private theorem filtration_lt {t : ℝ≥0} (ht : t < 1) :
    filtration t = brownianUsualFiltration (speed t) := by
  change (if clock t = ⊤ then completedMeasurableSpace gaussianLimit else
    brownianUsualFiltration (clock t).untopA) = brownianUsualFiltration (speed t)
  rw [clock, ite_eq_left ht, ite_eq_right WithTop.coe_ne_top, WithTop.untopA_coe]

/-- The accelerating clock leaves the initial Brownian information unchanged. -/
theorem filtration_zero : filtration 0 = brownianUsualFiltration 0 := by
  rw [filtration_lt zero_lt_one]
  simp [speed]

private theorem filtration_ge {t : ℝ≥0} (ht : 1 ≤ t) :
    filtration t = completedMeasurableSpace gaussianLimit := by
  simp [filtration, Filtration.indexComap, terminalFiltration, clock, ht.not_gt]

instance : filtration.IsComplete law := by
  constructor
  intro A hA t
  by_cases ht : t < 1
  · rw [filtration_lt ht]
    exact Filtration.IsComplete.measurableSet_of_null hA _
  · rw [filtration_ge (le_of_not_gt ht)]
    exact (brownianUsualFiltration.le 0) _
      (Filtration.IsComplete.measurableSet_of_null hA (0 : ℝ≥0))

instance : filtration.IsRightContinuous := by
  constructor
  intro t
  by_cases ht : t < 1
  · rw [filtration_lt ht]
    have he : brownianUsualFiltration.rightCont (speed t) = brownianUsualFiltration (speed t) :=
      congrArg (fun F : Filtration ℝ≥0 (completedMeasurableSpace gaussianLimit) ↦ F (speed t))
        (Filtration.IsRightContinuous.eq (𝓕 := brownianUsualFiltration))
    refine le_trans ?_ he.le
    rw [brownianUsualFiltration.rightCont_eq]
    refine le_iInf₂ fun u hu ↦ ?_
    have htu : t < compress u := by
      rw [← compress_speed ht]
      exact compress_strictMono hu
    have hle : filtration.rightCont t ≤ filtration (compress u) :=
      (filtration.rightCont_eq t).trans_le (iInf₂_le _ htu)
    simpa only [filtration_lt (compress_lt_one u), speed_compress] using hle
  · rw [filtration_ge (le_of_not_gt ht)]
    exact filtration.rightCont.le t

/-- The canonical Brownian motion, recentered to start at zero on every path. -/
noncomputable def centered (t : ℝ≥0) (ω : Ω) : ℝ := brownian t ω - brownian 0 ω

private theorem centered_brownian : IsFilteredPreBrownian centered brownianUsualFiltration law := by
  refine brownian_usual_filtered.congr (fun t ↦ (brownian_usual_filtered.stronglyAdapted t).sub
    ((brownian_usual_filtered.stronglyAdapted 0).mono (brownianUsualFiltration.mono zero_le)))
    fun t ↦ ?_
  filter_upwards [brownian_usual_filtered.eval_zero_ae_eq_zero] with ω h
  simp [centered, h]

private theorem continuous_centered (ω : Ω) : Continuous (centered · ω) :=
  (continuous_brownian ω).sub continuous_const

/-- The first passage to `1 - c` before modifying the null set of paths which never hit. -/
noncomputable def rawHit (c : ℝ) := hittingAfter centered (Ici (1 - c)) 0

private theorem ae_rawHit_ne_top {c : ℝ} (hc : c < 1) :
    ∀ᵐ ω ∂law, rawHit c ω ≠ ⊤ := by
  have hB : IsBrownianReal centered law :=
    ⟨centered_brownian.toIsPreBrownianReal, ae_of_all _ continuous_centered⟩
  exact hB.ae_hittingAfter_Ici_ne_top
    (fun t ↦ ((centered_brownian.stronglyAdapted t).mono (brownianUsualFiltration.le t)).measurable)
    (sub_pos.mpr hc)

/-- Replace a path that never hits by the deterministic path `u ↦ u` on the exceptional null set.
This keeps the martingale and gives a finite passage time on every sample path. -/
noncomputable def driver (c : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if rawHit c ω = ⊤ then t else centered t ω

private theorem driver_continuous (c : ℝ) (ω : Ω) : Continuous (driver c · ω) := by
  by_cases h : rawHit c ω = ⊤
  · simpa [driver, h] using (NNReal.continuous_coe : Continuous ((↑) : ℝ≥0 → ℝ))
  · simpa [driver, h] using continuous_centered ω

private theorem driver_zero (c : ℝ) (ω : Ω) : driver c 0 ω = 0 := by
  simp [driver, centered]

private theorem driver_martingale {c : ℝ} (hc : c < 1) :
    Martingale (driver c) brownianUsualFiltration law := by
  let := centered_brownian
  have h := IsPreBrownianReal.isMartingale centered brownianUsualFiltration law
  have hm (t : ℝ≥0) : MeasurableSet[brownianUsualFiltration t] {ω | rawHit c ω = ⊤} :=
    Filtration.IsComplete.measurableSet_of_null (by simpa using ae_iff.1 (ae_rawHit_ne_top hc)) t
  refine h.congr (fun t ↦ ?_) (fun t ↦ ?_)
  · exact stronglyMeasurable_const.piecewise (hm t) (h.stronglyAdapted t)
  · filter_upwards [ae_rawHit_ne_top hc] with ω hω
    simp [driver, hω]

/-- The first passage of the modified driver to `1 - c`. -/
noncomputable def hit (c : ℝ) := hittingAfter (driver c) (Ici (1 - c)) 0

private theorem hit_ne_top (c : ℝ) (ω : Ω) : hit c ω ≠ ⊤ := by
  by_cases hω : rawHit c ω = ⊤
  · have hle : hit c ω ≤ (Real.toNNReal (1 - c) : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem zero_le (by simp [driver, hω])
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
    have hm : centered s ω ∈ Ici (1 - c) :=
      hittingAfter_mem_of_isClosed isClosed_Ici (continuous_centered ω) hs.symm
    have hle : hit c ω ≤ (s : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem zero_le (show driver c s ω ∈ Ici (1 - c) by
        rwa [show driver c s ω = centered s ω from ite_eq_right hω])
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

private theorem hit_stopping {c : ℝ} (hc : c < 1) : IsStoppingTime brownianUsualFiltration (hit c) :=
  isStoppingTime_hittingAfter_of_isClosed (fun t ↦ ((driver_martingale hc).stronglyAdapted t).measurable)
    (driver_continuous c) isClosed_Ici

private theorem driver_hit {c : ℝ} (hc : c < 1) (ω : Ω) :
    driver c ((hit c ω).untopA) ω = 1 - c := by
  have hσ : ((hit c ω).untopA : WithTop ℝ≥0) = hit c ω := WithTop.coe_untopA (hit_ne_top c ω)
  have hlo := hittingAfter_mem_of_isClosed isClosed_Ici (driver_continuous c ω) hσ.symm
  refine le_antisymm ?_ hlo
  rcases eq_or_ne (hit c ω).untopA 0 with h0 | h0
  · rw [h0, driver_zero]
    linarith
  · exact mem_of_le_hittingAfter (s := Ici (1 - c)) isClosed_Iic (fun _ hx ↦ le_of_not_ge hx)
      (driver_continuous c ω) (pos_iff_ne_zero.mpr h0) hσ.le

private theorem driver_stopped_le {c : ℝ} (hc : c < 1) (u : ℝ≥0) (ω : Ω) :
    stoppedProcess (driver c) (hit c) u ω ≤ 1 - c := by
  let v := (min (u : WithTop ℝ≥0) (hit c ω)).untopA
  change driver c v ω ≤ 1 - c
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, driver_zero]
    linarith
  · exact mem_of_le_hittingAfter (s := Ici (1 - c)) isClosed_Iic (fun _ hx ↦ le_of_not_ge hx)
      (driver_continuous c ω) (pos_iff_ne_zero.mpr h0)
      ((coe_untopA_min u _).le.trans (min_le_right _ _))

/-- The accelerated stopped Brownian deflator, frozen at `c` from time one onward. -/
noncomputable def deflator (c : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < 1 then 1 - stoppedProcess (driver c) (hit c) (speed t) ω else c

/-- Before trading, the accelerated reference starts at one. -/
@[simp] theorem deflator_zero (c : ℝ) (ω : Ω) : deflator c 0 ω = 1 := by
  simp [deflator, speed, stoppedProcess, driver_zero]

/-- From time one on, the reference equals its strictly positive floor. -/
@[simp] theorem deflator_of_one_le (c : ℝ) {t : ℝ≥0} (ht : 1 ≤ t) (ω : Ω) :
    deflator c t ω = c := ite_eq_right ht.not_gt

/-- The stopped Brownian excursion cannot push the reference below the floor. -/
theorem le_deflator {c : ℝ} (hc : c < 1) (t : ℝ≥0) (ω : Ω) : c ≤ deflator c t ω := by
  by_cases ht : t < 1
  · rw [deflator, ite_eq_left ht]
    linarith [driver_stopped_le hc (speed t) ω]
  · rw [deflator_of_one_le c (le_of_not_gt ht)]

private theorem brownianStopped_martingale {c : ℝ} (hc : c < 1) :
    Martingale (stoppedProcess (driver c) (hit c)) brownianUsualFiltration law :=
  martingale_stoppedProcess_of_zero (driver_martingale hc) (driver_continuous c) (driver_zero c)
    (hit_stopping hc)

/-- The reference is adapted to the accelerated completed market information. -/
theorem adapted_deflator {c : ℝ} (hc : c < 1) : StronglyAdapted filtration (deflator c) := by
  intro t
  by_cases ht : t < 1
  · change StronglyMeasurable[filtration t] (deflator c t)
    have e : deflator c t = fun ω ↦ 1 - stoppedProcess (driver c) (hit c) (speed t) ω :=
      funext fun _ ↦ ite_eq_left ht
    rw [filtration_lt ht, e]
    exact stronglyMeasurable_const.sub ((brownianStopped_martingale hc).stronglyAdapted (speed t))
  · change StronglyMeasurable[filtration t] (deflator c t)
    rw [show deflator c t = fun _ ↦ c from funext (deflator_of_one_le c (le_of_not_gt ht))]
    exact stronglyMeasurable_const

/-- The stopped path joins the constant terminal floor continuously. -/
theorem continuous_deflator {c : ℝ} (hc : c < 1) (ω : Ω) : Continuous (deflator c · ω) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases ht : t < 1
  · refine (ContinuousAt.sub (continuousAt_const (y := (1 : ℝ)))
      (((driver_continuous c ω).stoppedProcess (hit c)).continuousAt.comp
        (continuousAt_speed ht))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (ite_eq_left (show s < 1 from hs)).symm
  · let u := (hit c ω).untopA
    have hu : (u : WithTop ℝ≥0) = hit c ω := WithTop.coe_untopA (hit_ne_top c ω)
    refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [Ioi_mem_nhds ((compress_lt_one u).trans_le (le_of_not_gt ht))] with s hs
    by_cases hs' : s < 1
    · have hus : u ≤ speed s :=
        (speed_compress u).symm.le.trans
          (speed_strictMonoOn.monotoneOn (compress_lt_one u) hs' hs.le)
      rw [deflator, ite_eq_left hs', stoppedProcess, ← hu, min_eq_right (WithTop.coe_le_coe.mpr hus),
        WithTop.untopA_coe, driver_hit hc]
      ring
    · exact (deflator_of_one_le c (le_of_not_gt hs') ω).symm

private theorem clock_compress (u : ℝ≥0) : clock (compress u) = u := by
  rw [clock, ite_eq_left (compress_lt_one u), speed_compress]

private noncomputable def cap (r : ℝ≥0) (u : WithTop ℝ≥0) : ℝ≥0 :=
  (min u (r : WithTop ℝ≥0)).untopA

private theorem coe_cap (r : ℝ≥0) (u : WithTop ℝ≥0) :
    (cap r u : WithTop ℝ≥0) = min u (r : WithTop ℝ≥0) :=
  WithTop.coe_untopA (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

private theorem cap_mono (r : ℝ≥0) : Monotone (cap r) :=
  fun _ _ h ↦ WithTop.coe_le_coe.mp (by simpa only [coe_cap] using min_le_min_right (r : WithTop ℝ≥0) h)

private theorem martingale_cap {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M brownianUsualFiltration law) (r : ℝ≥0) :
    Martingale (fun u ↦ M (cap r u)) terminalFiltration law := by
  refine martingale_iff_setIntegral_eq.mpr ⟨fun u ↦ ?_, fun u ↦ hM.integrable _, ?_⟩
  · change StronglyMeasurable[terminalFiltration u] (M (cap r u))
    change StronglyMeasurable[if u = ⊤ then completedMeasurableSpace gaussianLimit
      else brownianUsualFiltration u.untopA] (M (cap r u))
    by_cases hu : u = ⊤
    · rw [ite_eq_left hu]
      exact (hM.stronglyAdapted (cap r u)).mono (brownianUsualFiltration.le _)
    · have hle : cap r u ≤ u.untopA := by
        rw [← WithTop.coe_le_coe, coe_cap, WithTop.coe_untopA hu]
        exact min_le_left _ _
      rw [ite_eq_right hu]
      exact (hM.stronglyAdapted _).mono (brownianUsualFiltration.mono hle)
  · intro s t hst A hA
    by_cases hs : s ≤ (r : WithTop ℝ≥0)
    · have hs' := ne_top_of_le_ne_top WithTop.coe_ne_top hs
      have hcap : cap r s = s.untopA := by rw [cap, min_eq_left hs]
      refine hM.setIntegral_eq (cap_mono r hst) ?_
      change MeasurableSet[if s = ⊤ then completedMeasurableSpace gaussianLimit
        else brownianUsualFiltration s.untopA] A at hA
      rw [ite_eq_right hs'] at hA
      rwa [hcap]
    · have he (v : WithTop ℝ≥0) (hv : (r : WithTop ℝ≥0) ≤ v) : cap r v = r := by
        rw [cap, min_eq_right hv, WithTop.untopA_coe]
      rw [he s (le_of_not_ge hs), he t ((le_of_not_ge hs).trans hst)]

private theorem deflator_eq_clock {c : ℝ} (hc : c < 1) (t : ℝ≥0) (ω : Ω) :
    deflator c t ω = 1 - driver c ((min (clock t) (hit c ω)).untopA) ω := by
  by_cases ht : t < 1
  · simp [deflator, clock, ht, stoppedProcess]
  · rw [deflator, ite_eq_right ht, clock, ite_eq_right ht, min_eq_right le_top, driver_hit hc]
    ring

private def cutoff (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private theorem cutoff_mono : Monotone cutoff :=
  fun _ _ h ↦ add_le_add_left (Nat.cast_le.mpr h) 1

private noncomputable def localizer (c : ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if hit c ω ≤ (cutoff n : WithTop ℝ≥0) then ⊤ else compress (cutoff n)

private theorem localizer_pos (c : ℝ) (n : ℕ) (ω : Ω) : ⊥ < localizer c n ω := by
  unfold localizer
  split_ifs
  · exact WithTop.coe_lt_top _
  · exact WithTop.coe_lt_coe.mpr (by unfold compress cutoff; positivity : 0 < compress (cutoff n))

private theorem localizer_stopping {c : ℝ} (hc : c < 1) (n : ℕ) :
    IsStoppingTime filtration (localizer c n) := by
  intro t
  by_cases hnt : compress (cutoff n) ≤ t
  · have he : {ω | localizer c n ω ≤ (t : WithTop ℝ≥0)} =
        {ω | hit c ω ≤ (cutoff n : WithTop ℝ≥0)}ᶜ := by
      ext ω
      have hnt' : (compress (cutoff n) : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.mpr hnt
      change (if hit c ω ≤ (cutoff n : WithTop ℝ≥0) then ⊤ else
        (compress (cutoff n) : WithTop ℝ≥0)) ≤ (t : WithTop ℝ≥0) ↔
        ¬ hit c ω ≤ (cutoff n : WithTop ℝ≥0)
      split_ifs with h
      · exact iff_of_false (WithTop.coe_lt_top t).not_ge (fun hn ↦ hn h)
      · exact iff_of_true hnt' h
    rw [he]
    apply filtration.mono hnt
    rw [filtration_lt (compress_lt_one _), speed_compress]
    exact ((hit_stopping hc) _).compl
  · have he : {ω | localizer c n ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      have hnt' : ¬ (compress (cutoff n) : WithTop ℝ≥0) ≤ t :=
        fun h ↦ hnt (WithTop.coe_le_coe.mp h)
      change (if hit c ω ≤ (cutoff n : WithTop ℝ≥0) then ⊤ else
        (compress (cutoff n) : WithTop ℝ≥0)) ≤ (t : WithTop ℝ≥0) ↔ False
      split_ifs
      · exact iff_false_intro (WithTop.coe_lt_top t).not_ge
      · exact iff_false_intro hnt'
    rw [he]
    exact @MeasurableSet.empty Ω (filtration t)

private theorem localizer_isLocalizingSequence {c : ℝ} (hc : c < 1) :
    IsLocalizingSequence filtration (localizer c) law where
  isStoppingTime := localizer_stopping hc
  mono := ae_of_all _ fun ω m n hmn ↦ by
    have hmn' : (cutoff m : WithTop ℝ≥0) ≤ cutoff n := WithTop.coe_le_coe.mpr (cutoff_mono hmn)
    by_cases hn : hit c ω ≤ (cutoff n : WithTop ℝ≥0)
    · exact le_top.trans_eq (ite_eq_left hn).symm
    · have hm : ¬ hit c ω ≤ (cutoff m : WithTop ℝ≥0) := fun hm ↦ hn (hm.trans hmn')
      simpa only [localizer, ite_eq_right hm, ite_eq_right hn, WithTop.coe_le_coe] using
        compress_strictMono.monotone (cutoff_mono hmn)
  tendsto_top := ae_of_all _ fun ω ↦ by
    have ht : Tendsto cutoff atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_self_add) (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_ge_atTop (hit c ω).untopA] with n hn
    have hle : hit c ω ≤ (cutoff n : WithTop ℝ≥0) := by
      rw [← WithTop.coe_untopA (hit_ne_top c ω), WithTop.coe_le_coe]
      exact hn
    exact (ite_eq_left hle).symm

private theorem stopped_deflator_eq {c : ℝ} (hc : c < 1) (n : ℕ) :
    stoppedProcess (deflator c) (localizer c n) =
      fun t ω ↦ 1 - stoppedProcess (driver c) (hit c) (cap (cutoff n) (clock t)) ω := by
  funext t ω
  have hcap := coe_cap (cutoff n) (clock t)
  by_cases h : hit c ω ≤ (cutoff n : WithTop ℝ≥0)
  · rw [stoppedProcess, localizer, ite_eq_left h, min_eq_left le_top, WithTop.untopA_coe,
      deflator_eq_clock hc, stoppedProcess, hcap, min_assoc, min_eq_right h]
  · rw [stoppedProcess, localizer, ite_eq_right h, ← WithTop.coe_min, WithTop.untopA_coe,
      deflator_eq_clock hc, stoppedProcess, hcap, clock_mono.map_min, clock_compress]

private theorem stopped_deflator_martingale {c : ℝ} (hc : c < 1) (n : ℕ) :
    Martingale (stoppedProcess (deflator c) (localizer c n)) filtration law := by
  rw [stopped_deflator_eq hc]
  exact (martingale_const filtration law (1 : ℝ)).sub
    ((martingale_cap (brownianStopped_martingale hc) (cutoff n)).indexComap clock_mono)

/-- The accelerated, continuously stopped Brownian deflator is a local martingale. -/
theorem isLocalMartingale_deflator {c : ℝ} (hc : c < 1) :
    IsLocalMartingale (deflator c) filtration law := by
  refine ⟨localizer c, localizer_isLocalizingSequence hc, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq (localizer_pos c n)]
  exact ⟨stopped_deflator_martingale hc n, fun ω ↦
    ((continuous_deflator hc ω).stoppedProcess _).isCadlag⟩

/-- It is strictly local: its initial and terminal values have different means. -/
theorem not_martingale_deflator {c : ℝ} (hc : c < 1) :
    ¬ Martingale (deflator c) filtration law := by
  intro h
  have he := h.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp at he
  exact hc.ne he.symm

/-- The single stock is quoted in units of cash. -/
noncomputable def stock (c : ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (deflator c t ω)⁻¹

private theorem deflator_pos {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (t : ℝ≥0) (ω : Ω) :
    0 < deflator c t ω :=
  hc.trans_le (le_deflator hc₁ t ω)

theorem adapted_stock {c : ℝ} (hc₁ : c < 1) (i : Unit) :
    StronglyAdapted filtration (stock c i) :=
  fun t ↦ ((adapted_deflator hc₁ t).measurable.inv).stronglyMeasurable

theorem continuous_stock {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (i : Unit) (ω : Ω) :
    Continuous (stock c i · ω) :=
  (continuous_deflator hc₁ ω).inv₀ fun t ↦ (deflator_pos hc hc₁ t ω).ne'

/-- The one-stock market with unit cash numéraire and reference law `law`. -/
noncomputable def market {c : ℝ} (hc₁ : c < 1) : Market Unit Ω where
  P := law
  𝓕 := filtration
  asset := stock c
  numeraire := fun _ _ ↦ 1
  numeraire_pos := fun _ _ ↦ one_pos
  asset_adapted := adapted_stock hc₁
  numeraire_adapted := fun _ ↦ stronglyMeasurable_const

private theorem deflator_min_one (c : ℝ) (t : ℝ≥0) :
    deflator c (min t 1) = deflator c t := by
  rcases le_total t 1 with ht | ht
  · rw [min_eq_left ht]
  · ext ω
    rw [min_eq_right ht, deflator_of_one_le c le_rfl, deflator_of_one_le c ht]

private theorem exists_stopped_density {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (n : ℕ) :
    ∃ Q : Measure Ω, IsEquivProbMeasure law Q ∧
      IsDensityProcess filtration law Q (stoppedProcess (deflator c) (localizer c n)) := by
  let L := stoppedProcess (deflator c) (localizer c n)
  have hL : Martingale L filtration law := stopped_deflator_martingale hc₁ n
  have hp (t : ℝ≥0) (ω : Ω) : 0 < L t ω := deflator_pos hc hc₁ _ _
  have hL0 : L 0 = fun _ ↦ 1 := by ext ω; simp [L, stoppedProcess]
  have hLf (t : ℝ≥0) (ht : 1 ≤ t) : L t = L 1 := by
    funext ω
    simp only [L, stoppedProcess]
    nth_rw 1 [← deflator_min_one c ((min (t : WithTop ℝ≥0) (localizer c n ω)).untopA)]
    rw [min_untopA_min, min_eq_right ht]
  let Q := law.withDensity fun ω ↦ ENNReal.ofReal (L 1 ω)
  have hmean := hL.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, hL0, integral_const, probReal_univ, one_smul] at hmean
  have hQ : IsEquivProbMeasure law Q :=
    isEquivProbMeasure_withDensity_of_isProbabilityMeasure law
      (hL.integrable 1).aemeasurable (ae_of_all _ (hp 1)) ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hL.integrable 1) (ae_of_all _ fun ω ↦ (hp 1 ω).le),
          ← hmean, ENNReal.ofReal_one]⟩
  have := hQ.isProb
  refine ⟨Q, hQ, isDensityProcess_of_setIntegral_eq hL.stronglyAdapted
    (fun ω ↦ ((continuous_deflator hc₁ ω).stoppedProcess _).isCadlag)
    (fun t ↦ ae_of_all _ fun ω ↦ (hp t ω).le) hL.integrable (fun t A hA ↦ ?_)⟩
  have hA' := filtration.le t A hA
  have he : ∫ ω in A, L 1 ω ∂law = Q.real A := by
    dsimp only [Q, measureReal_def]
    have hnn : ∀ᵐ ω ∂law.restrict A, 0 ≤ L 1 ω := ae_of_all _ fun ω ↦ (hp 1 ω).le
    rw [withDensity_apply _ hA', ← ofReal_integral_eq_lintegral_ofReal
      (hL.integrable 1).integrableOn hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  rcases le_total t 1 with ht | ht
  · exact (hL.setIntegral_eq ht hA).trans he
  · change (∫ ω in A, L t ω ∂law) = Q.real A
    rw [hLf t ht, he]

private theorem stopped_stock_martingale {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {n : ℕ}
    (hD : IsDensityProcess filtration law Q (stoppedProcess (deflator c) (localizer c n)))
    (i : Unit) : Martingale (stoppedProcess (stock c i) (localizer c n)) filtration Q := by
  let S := stoppedProcess (stock c i) (localizer c n)
  have hS := stronglyAdapted_stoppedProcess (adapted_stock hc₁ i)
    (fun ω ↦ (continuous_stock hc hc₁ i ω).isCadlag.isRightContinuous) (localizer_stopping hc₁ n)
  have hSc (ω : Ω) := (continuous_stock hc hc₁ i ω).stoppedProcess (localizer c n)
  have he : S * stoppedProcess (deflator c) (localizer c n) = fun _ _ ↦ 1 := by
    ext t ω
    simp only [S, Pi.mul_apply, stoppedProcess, stock]
    exact inv_mul_cancel₀ (deflator_pos hc hc₁ _ _).ne'
  have htop : IsStoppingTime filtration (fun _ ↦ (⊤ : WithTop ℝ≥0)) := by simp [IsStoppingTime]
  have h := hD.martingale_stoppedProcess_iff hS
    (fun ω ↦ (hSc ω).isCadlag.isRightContinuous) htop
  simp only [stoppedProcess_const_top] at h
  apply h.2
  change Martingale (S * stoppedProcess (deflator c) (localizer c n)) filtration law
  rw [he]
  exact martingale_const filtration law 1

/-- The stock is an integrator: locally, the stopped density gives an equivalent law under
which the stopped stock is a true martingale. The control measures then glue under `law`. -/
theorem stock_isIntegrator {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (i : Unit) :
    IsIntegrator filtration law (stock c i) where
  adapted := adapted_stock hc₁ i
  cadlag ω := (continuous_stock hc hc₁ i ω).isCadlag
  control T := by
    apply exists_isControlMeasure_of_locally (X := stock c i) _ T
    refine ⟨localizer c, localizer_isLocalizingSequence hc₁, fun n ↦ ?_⟩
    rw [stoppedProcess_indicator_eq (localizer_pos c n)]
    obtain ⟨Q, hQ, hD⟩ := exists_stopped_density hc hc₁ n
    have := hQ.isProb
    have hm := stopped_stock_martingale hc hc₁ hD i
    have hSc (ω : Ω) := ((continuous_stock hc hc₁ i ω).stoppedProcess (localizer c n)).isCadlag
    have hI := isIntegrator_of_isLocalMartingale (.of_prop ⟨hm, hSc⟩) hm.stronglyAdapted hSc
    exact (hI.of_absolutelyContinuous hQ.ac').control

private theorem isClockDeflator_deflator_of_one_le {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    {T : ℝ≥0} (hT : 1 ≤ T) : IsClockDeflator filtration law (stock c) T (deflator c) := by
  refine ⟨adapted_deflator hc₁, fun ω ↦ (continuous_deflator hc₁ ω).isCadlag,
    ae_of_all _ fun ω t ↦ deflator_pos hc hc₁ t ω, ae_of_all _ (deflator_zero c),
    isLocalMartingale_deflator hc₁, ?_⟩
  intro x Y hY
  obtain ⟨H, hH⟩ := hY.exists_integrand
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + Y (min t T) ω
  change IsLocalMartingale (W * fun t ↦ deflator c (min t T)) filtration law
  have hz : (fun t ↦ deflator c (min t T)) = deflator c := by
    funext t
    rw [← deflator_min_one c (min t T), min_right_comm,
      min_eq_left ((min_le_right t 1).trans hT), deflator_min_one]
  rw [hz]
  apply (isStable_martingale (𝓕 := filtration) (P := law)).locally_locally_iff'.mp
  refine ⟨localizer c, localizer_isLocalizingSequence hc₁, fun n ↦ ?_⟩
  change IsLocalMartingale (stoppedProcess
    (fun i ↦ {ω | ⊥ < localizer c n ω}.indicator ((W * deflator c) i)) (localizer c n)) filtration law
  rw [stoppedProcess_indicator_eq (localizer_pos c n)]
  obtain ⟨Q, hQ, hD⟩ := exists_stopped_density hc hc₁ n
  have := hQ.isProb
  have : filtration.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hσ := localizer_stopping hc₁ n
  let cap : Ω → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
  have hcap : IsStoppingTime filtration cap := isStoppingTime_const filtration T
  have hJ := hH.stoppedProcess hcap
  have hJs := (isVectorIntegral_stoppedProcess_iff hJ.integrator hJ.predictable hσ).2
    (hJ.stoppedProcess hσ)
  have hs := (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').2 hJs
  have hYQ := hs.isLocalMartingale_of_ae_continuous
    (fun i ↦ let hm := stopped_stock_martingale hc hc₁ hD i
      isSigmaMartingale_of_isLocalMartingale
        (.of_prop ⟨hm, fun ω ↦ ((continuous_stock hc hc₁ i ω).stoppedProcess _).isCadlag⟩)
        hm.stronglyAdapted (fun ω ↦ ((continuous_stock hc hc₁ i ω).stoppedProcess _).isCadlag))
    (fun i ↦ ae_of_all _ fun ω ↦ (continuous_stock hc hc₁ i ω).stoppedProcess _)
  let Ws : ℝ≥0 → Ω → ℝ := stoppedProcess W (localizer c n)
  have hWs : Ws = (fun _ _ ↦ x) + stoppedProcess (stoppedProcess Y cap) (localizer c n) := by
    rfl
  have hWa : StronglyAdapted filtration Ws := by
    rw [hWs]
    exact fun t ↦ stronglyMeasurable_const.add (hs.adapted t)
  have hWc (ω : Ω) : IsCadlag (Ws · ω) := by
    simp only [hWs, Pi.add_apply]
    exact IsCadlag.const.add (hs.cadlag ω)
  have hWQ : IsLocalMartingale Ws filtration Q := by
    rw [hWs]
    exact isLocalMartingale_add (isLocalMartingale_const stronglyMeasurable_const) hYQ
  exact (hD.isLocalMartingale_iff hQ.ac hQ.ac' hWa hWc).1 hWQ

/-- The deflator makes every admissible stopped wealth a local martingale up to time one. -/
theorem isClockDeflator_deflator {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    IsClockDeflator filtration law (stock c) 1 (deflator c) :=
  isClockDeflator_deflator_of_one_le hc hc₁ le_rfl

/-- The same deflator works for every deterministic horizon. Beyond time one it is frozen,
and an earlier horizon uses the horizon-one deflator without changing it. -/
theorem isClockDeflator_deflator_allDates {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (T : ℝ≥0) :
    IsClockDeflator filtration law (stock c) T (deflator c) := by
  rcases le_total T 1 with hT | hT
  · exact (isClockDeflator_deflator hc hc₁).mono hT
  · exact isClockDeflator_deflator_of_one_le hc hc₁ hT

private theorem stock_norm_le {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) (i : Unit) (t : ℝ≥0) (ω : Ω) :
    ‖stock c i t ω‖ ≤ c⁻¹ := by
  rw [stock, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (deflator_pos hc hc₁ t ω))]
  exact inv_le_inv₀ (deflator_pos hc hc₁ t ω) hc |>.2 (le_deflator hc₁ t ω)

/-- No probability law makes the bounded stopped stock a local martingale: its deterministic
terminal price is strictly larger than its deterministic initial price. -/
theorem not_isLocalMartingale_stock {c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    (Q : Measure Ω) [IsProbabilityMeasure Q] :
    ¬ IsLocalMartingale (fun t ↦ stock c () (min t 1)) filtration Q := by
  intro hQ
  have hM := bounded_localMartingale_is_martingale hQ
    (fun t ↦ (adapted_stock hc₁ () _).mono (filtration.mono (min_le_left _ _)))
    (fun t ω ↦ stock_norm_le hc hc₁ () (min t 1) ω)
  have he := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp [stock] at he
  exact hc₁.ne he

/-- There is no equivalent local-martingale law for the stock stopped at horizon one. -/
theorem not_nonempty_localMartingaleLaws {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    ¬ (localMartingaleLaws filtration law (fun i t ↦ stock c i (min t 1))).Nonempty := by
  rintro ⟨Q, hQ⟩
  have := hQ.1.isProb
  exact not_isLocalMartingale_stock hc hc₁ Q (hQ.2 ())

/-- The unit-cash market has no equivalent local pricing law at time one. -/
theorem not_nonempty_marketLocalPricingLaws {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    ¬ ((market hc₁).localPricingLaws 1).Nonempty := by
  rintro ⟨Q, hQ⟩
  have hcad (i : Unit) (ω : Ω) :
      IsCadlag (fun t ↦ (market hc₁).deflated i (min t 1) ω) := by
    have h : Continuous (fun t : ℝ≥0 ↦ stock c i (min t 1) ω) :=
      (continuous_stock hc hc₁ i ω).comp (continuous_id.min continuous_const)
    have he : (fun t ↦ (market hc₁).deflated i (min t 1) ω) =
        fun t ↦ stock c i (min t 1) ω := funext fun _ ↦ div_one _
    rw [he]
    exact h.isCadlag
  obtain ⟨hQe, hgain⟩ := (Market.mem_localPricingLaws_iff hcad).mp hQ
  have := hQe.isProb
  refine not_isLocalMartingale_stock hc hc₁ Q ?_
  have he : (market hc₁).priceGain 1 () + (fun _ _ ↦ 1) = fun t ↦ stock c () (min t 1) := by
    funext t ω
    simp [Market.priceGain, Market.deflated, market, stock]
  rw [← he]
  exact isLocalMartingale_add (hgain ()) (isLocalMartingale_const stronglyMeasurable_const)

/-- Unit-capital terminal wealth is bounded in probability even though the market admits no
equivalent local pricing law. -/
theorem bounded_terminal_wealth_without_pricing_law {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    BoundedInMeasure law ((· 1) '' admissibleWealth filtration law (stock c) 1) ∧
      ¬ ((market hc₁).localPricingLaws 1).Nonempty :=
  ⟨(isClockDeflator_deflator hc hc₁).boundedInMeasure_admissibleWealth (stock_isIntegrator hc hc₁),
    not_nonempty_marketLocalPricingLaws hc hc₁⟩

/-- Finite-horizon NUPBR holds on every horizon even though no equivalent local pricing law
exists through time one. This supplies the market input to whole-clock financing. -/
theorem bounded_terminal_wealth_allDates_without_pricing_law
    {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    (∀ T : ℝ≥0, BoundedInMeasure law ((· T) '' admissibleWealth filtration law (stock c) T)) ∧
      ¬ ((market hc₁).localPricingLaws 1).Nonempty :=
  ⟨fun T ↦ (isClockDeflator_deflator_allDates hc hc₁ T).boundedInMeasure_admissibleWealth
    (stock_isIntegrator hc hc₁), not_nonempty_marketLocalPricingLaws hc hc₁⟩

/-- Terminal wealth boundedness gives an attainable maximal unit-capital wealth whose path
has a positive floor on the horizon, although this market has no equivalent pricing law. -/
theorem maximal_unit_wealth_stays_positive {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    (∃ X ∈ admissibleWealth filtration law (stock c) 1, (∀ᵐ ω ∂law, 1 ≤ X 1 ω) ∧
      (∀ᵐ ω ∂law, ∃ b > (0 : ℝ), ∀ t ≤ 1, b ≤ X t ω) ∧
      IsAsymptoticallyMaximal law ((· 1) '' admissibleWealth filtration law (stock c) 1) (X 1)) ∧
      ¬ ((market hc₁).localPricingLaws 1).Nonempty :=
  ⟨exists_maximal_admissibleWealth_of_boundedInMeasure (stock_isIntegrator hc hc₁)
      (bounded_terminal_wealth_without_pricing_law hc hc₁).1,
    not_nonempty_marketLocalPricingLaws hc hc₁⟩

/-- The accelerated market has no nonconstant initial observable, even under the completed law. -/
theorem initial_observation_constant (f : Ω → ℝ) (hf : StronglyMeasurable[filtration 0] f) :
    ∃ a : ℝ, f =ᵐ[law] fun _ ↦ a := by
  rw [filtration_zero] at hf
  exact isBrownianReal_brownian.exists_ae_eq_constant_of_usual_initial
    measurable_brownian continuous_brownian hf

/-- The actual optimal consumption at the single half-unit clock payment is `4x` for initial
wealth `x`. The marginal value is `1/(2x)`, even though this market admits no local pricing law. -/
theorem log_optimum_without_pricing_law {x : ℝ} (hx : 0 < x) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra filtration
    let hκ := TerminalDeflatorLog.terminalClock filtration (T := 1) (c := 1 / 2)
      (by norm_num) (by norm_num)
    let μ := hκ.optionalClockMeasure 1 law
    let C := polarL0 μ (clockDeflatorRates filtration law (stock (1 / 2)) 1)
    let u := randomPrimalUtilityValue μ (fun _ ↦ Real.log) C
    ¬ ((market (by norm_num : (1 / 2 : ℝ) < 1)).localPricingLaws 1).Nonempty ∧
      u x = ((1 / 2 * Real.log (4 * x) : ℝ) : EReal) ∧
      hκ.FinancesRate law (stock (1 / 2)) 1 x (fun _ ↦ 4 * x) ∧
      HasDerivAt (fun a ↦ (u a).toReal) ((1 / 2) / x) x := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra filtration
  intro hκ μ C u
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  have h := TerminalDeflatorLog.logUtility_of_terminalDeflator (P := law) (𝓕 := filtration) (T := 1)
    (Z := deflator (1 / 2)) (c := 1 / 2) (z := 1 / 2)
    (by norm_num) hp hl.le hp hl (stock_isIntegrator hp hl ()) (isClockDeflator_deflator hp hl)
    (.of_forall fun ω ↦ deflator_of_one_le _ (le_refl 1) ω)
    initial_observation_constant hx
  have hr : x / (1 / 2 * (1 / 2 : ℝ)) = 4 * x := by ring
  have hv := h.1
  have hf := h.2.1
  rw [hr] at hv hf
  exact ⟨not_nonempty_marketLocalPricingLaws hp hl, hv, hf, h.2.2.2.2.1⟩

/-- Two unit withdrawals, one at the end of trading and one after the stock is frozen. -/
noncomputable def twoDateClock : ℝ≥0 → Ω → ℝ :=
  clockAtom (fun _ ↦ (1 : ℝ≥0)) (fun _ ↦ 1) +
    clockAtom (fun _ ↦ (2 : ℝ≥0)) (fun _ ↦ 1)

theorem twoDateClock_increasing : IsCadlagIncreasing filtration twoDateClock :=
  (TerminalDeflatorLog.terminalClock filtration (T := 1) one_pos zero_le_one).add
    (TerminalDeflatorLog.terminalClock filtration (T := 2) (by norm_num) zero_le_one)

private theorem twoDateClock_le (t : ℝ≥0) (ω : Ω) : twoDateClock t ω ≤ 2 := by
  change (if (↑(1 : ℝ≥0) : WithTop ℝ≥0) ≤ t then 1 else 0) +
    (if (↑(2 : ℝ≥0) : WithTop ℝ≥0) ≤ t then 1 else 0) ≤ (2 : ℝ)
  split_ifs <;> norm_num

private theorem twoDateClock_lintegral {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[optionalSigmaAlgebra filtration] f) :
    @lintegral _ (optionalSigmaAlgebra filtration)
      (twoDateClock_increasing.optionalClockMeasureHalfLine law) f =
      ∫⁻ ω, f (1, ω) + f (2, ω) ∂law := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra filtration
  have hAtom (u : ℝ≥0) (hu : 0 < u) (t : ℝ≥0) (ω : Ω) :
      (TerminalDeflatorLog.terminalClock filtration hu zero_le_one).pathMeasure t ω =
        if u ≤ t then Measure.dirac u else 0 := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (clockAtom_pathMeasure (η := fun _ ↦ (1 : ℝ)) (isStoppingTime_const filtration u)
        (fun _ ↦ WithTop.coe_lt_coe.mpr hu) stronglyMeasurable_const (fun _ ↦ zero_le_one)
        (ω := ω) (u := u) rfl t)
  have hprefix (n : ℕ) :
      ∫⁻ z, f z ∂twoDateClock_increasing.optionalClockMeasure n law =
      ∫⁻ ω, (if (1 : ℝ≥0) ≤ n then f (1, ω) else 0) +
        (if (2 : ℝ≥0) ≤ n then f (2, ω) else 0) ∂law := by
    rw [twoDateClock_increasing.lintegral_optionalClockMeasure hf]
    refine lintegral_congr fun ω ↦ ?_
    let h₁ := TerminalDeflatorLog.terminalClock filtration (T := 1) one_pos zero_le_one
    let h₂ := TerminalDeflatorLog.terminalClock filtration (T := 2) (by norm_num) zero_le_one
    change (∫⁻ t, f (t, ω) ∂(h₁.add h₂).pathMeasure n ω) = _
    rw [h₁.pathMeasure_add h₂, hAtom 1 one_pos, hAtom 2 (by norm_num), lintegral_add_measure]
    by_cases h1 : (1 : ℝ≥0) ≤ n <;> by_cases h2 : (2 : ℝ≥0) ≤ n <;>
      simp [h1, h2, lintegral_dirac]
  rw [twoDateClock_increasing.lintegral_optionalClockMeasureHalfLine hf]
  refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le 2 ?_)
  · rw [hprefix]
    refine lintegral_mono fun ω ↦ add_le_add ?_ ?_ <;> split_ifs <;> simp
  · rw [hprefix]
    norm_num

private theorem hold_finances_twoDate {x : ℝ} (hx : 0 < x) :
    twoDateClock_increasing.FinancesRateAllDates law (stock (1 / 2)) x (fun _ ↦ x) := by
  let hA := twoDateClock_increasing.const_smul hx.le
  refine ⟨x • twoDateClock, hA, .of_forall (fun ω t ↦ ?_), ?_⟩
  · rw [withDensity_const]
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [smul_apply, hA.pathMeasure_Iic, twoDateClock_increasing.pathMeasure_Iic, smul_eq_mul,
      ← ENNReal.ofReal_mul hx.le]
    rfl
  · let S := stock (1 / 2)
    have hp : (0 : ℝ) < 1 / 2 := by norm_num
    have hl : (1 / 2 : ℝ) < 1 := by norm_num
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ x * (S () t ω - S () 0 ω)
    have hshare := isVectorIntegral_single (S := S) (stock_isIntegrator hp hl) ()
    have hshares : IsVectorIntegral filtration law S (fun _ _ ↦ x) Y := by
      convert hshare.add_smul hshare (x - 1) using 1
      · funext i w
        cases i
        simp [Pi.add_apply, Pi.smul_apply]
      · funext t ω
        simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    refine ⟨_, Y, hshares, .of_forall fun ω t ↦ ?_⟩
    have he : x + Y t ω = x * S () t ω := by
      simp [Y, S, stock]
      ring
    change x * twoDateClock t ω ≤ x + Y t ω
    rw [he]
    rcases lt_or_ge t 1 with ht | ht
    · have h1 : ¬ (↑(1 : ℝ≥0) : WithTop ℝ≥0) ≤ t := fun h ↦
        ht.not_ge (WithTop.coe_le_coe.mp h)
      have h2 : ¬ (↑(2 : ℝ≥0) : WithTop ℝ≥0) ≤ t := fun h ↦
        ht.not_ge ((by norm_num : (1 : ℝ≥0) ≤ 2).trans (WithTop.coe_le_coe.mp h))
      have hzero : twoDateClock t ω = 0 := by
        change (if (↑(1 : ℝ≥0) : WithTop ℝ≥0) ≤ t then 1 else 0) +
          (if (↑(2 : ℝ≥0) : WithTop ℝ≥0) ≤ t then 1 else 0) = (0 : ℝ)
        rw [if_neg h1, if_neg h2, add_zero]
      rw [hzero, mul_zero]
      exact mul_nonneg hx.le (inv_pos.mpr (deflator_pos hp hl t ω)).le
    · have hstock : S () t ω = 2 := by norm_num [S, stock, deflator_of_one_le _ ht]
      rw [hstock]
      exact mul_le_mul_of_nonneg_left (twoDateClock_le t ω) hx.le

/-- With two unit clock atoms the optimal log rate is `x` at each payment and expected
utility is `2 log x`. The same stock holding finances both payments. The market has no local
pricing law on the first prefix, but the whole-clock dual value is an infimum over its global
deflators, and the optional optimizer is attained and unique on the clock. -/
theorem twoDateLogOptimum_without_pricing_law {x : ℝ} (hx : 0 < x) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra filtration
    let μ := twoDateClock_increasing.optionalClockMeasureHalfLine law
    let S := stock (1 / 2)
    let G := clockDeflatorRatesAllDates filtration law S
    let C := polarL0 μ G
    let U : (ℝ≥0 × Ω) → ℝ → ℝ := fun _ ↦ Real.log
    ¬ ((market (by norm_num : (1 / 2 : ℝ) < 1)).localPricingLaws 1).Nonempty ∧
      twoDateClock_increasing.FinancesRateAllDates law S x (fun _ ↦ x) ∧
      randomPrimalUtilityValue μ U C x = ((2 * Real.log x : ℝ) : EReal) ∧
      HasOptionalUtilityOptimum μ (twoDateClock_increasing.FinancesRateAllDates law S x) x U C ∧
      ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ C) y = randomDualUtilityValue μ U G y := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra filtration
  intro μ S G C U
  let hκ := twoDateClock_increasing
  let Z := uncurry (deflator (1 / 2))
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  have hS := stock_isIntegrator hp hl
  have hZ := isClockDeflator_deflator_allDates hp hl
  have hG : Z ∈ G := ⟨_, hZ, rfl⟩
  have hGn : G ⊆ nonnegL0 μ := fun g hg ↦
    let hh := hκ.clockDeflatorRatesAllDates_pos hg
    ⟨hh.1.aemeasurable, hh.2.mono fun _ h ↦ h.le⟩
  have hZD : Z ∈ D := subset_polarL0_polarL0 hGn hG
  have hC₁ : (fun _ ↦ 1) ∈ C := by
    apply (hκ.financesRateAllDates_mul_iff_mem_polar (c := fun _ ↦ 1) measurable_const
      (fun _ ↦ zero_le_one) hZ hS initial_observation_constant one_pos).1
    simpa only [one_mul] using hold_finances_twoDate one_pos
  have hCD : IsUtilityDualPair μ C D :=
    ⟨(polarL0_polarL0_polarL0 hGn).symm, rfl, hC₁, Z, hZD,
      (hκ.clockDeflatorRatesAllDates_pos hG).2⟩
  have hmass : μ univ = 2 := by
    have hm := twoDateClock_lintegral (f := fun _ ↦ 1) measurable_const
    simpa [lintegral_const, show (1 : ℝ≥0∞) + 1 = 2 by norm_num] using hm
  have hμ : μ ≠ 0 := fun h ↦ by norm_num [h] at hmass
  have hbound (n : ℕ) : twoDateClock n ≤ᵐ[law] fun _ ↦ 2 :=
    .of_forall fun ω ↦ twoDateClock_le _ ω
  let : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasureHalfLine hbound
  have hconst (a : ℝ) : erealIntegral μ (fun _ ↦ (a : EReal)) = ((2 * a : ℝ) : EReal) := by
    rw [erealIntegral_coe (f := fun _ ↦ a) (integrable_const a), integral_const, measureReal_def,
      hmass]
    norm_num [smul_eq_mul]
  have hZe : Z =ᵐ[μ] fun _ ↦ 1 / 2 := by
    let E : Set (ℝ≥0 × Ω) := {z | Z z = 1 / 2}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (hκ.clockDeflatorRatesAllDates_pos hG).1 measurable_const
    have h1 (ω : Ω) : (1, ω) ∈ E := deflator_of_one_le _ le_rfl ω
    have h2 (ω : Ω) : (2, ω) ∈ E := deflator_of_one_le _ (by norm_num) ω
    apply ae_iff.mpr
    change μ Eᶜ = 0
    let f : ℝ≥0 × Ω → ℝ≥0∞ := Eᶜ.indicator fun _ ↦ 1
    calc
      μ Eᶜ = ∫⁻ z, f z ∂μ := by simp only [f, lintegral_indicator_const hE.compl, one_mul]
      _ = ∫⁻ ω, f (1, ω) + f (2, ω) ∂law :=
        twoDateClock_lintegral (measurable_const.indicator hE.compl)
      _ = 0 := by simp [f, h1, h2]
  have hU : IsRandomInadaUtility U := ⟨fun _ ↦ isInadaUtility_log, fun _ _ ↦ measurable_const⟩
  have hlower (a : ℝ) (ha : 0 < a) : ((2 * Real.log a : ℝ) : EReal) ≤ u a := by
    exact le_iSup₂_of_le (fun _ ↦ 1) hC₁ (by
      simpa only [U, mul_one, extendedUtility_of_pos _ ha, hconst] using (le_rfl :
        ((2 * Real.log a : ℝ) : EReal) ≤ ((2 * Real.log a : ℝ) : EReal)))
  have hcost (b : ℝ) (hb : 0 < b) :
      erealIntegral μ (fun z ↦ utilityConjugate Real.log (b * Z z)) =
      ((2 * (Real.log (b * (1 / 2))⁻¹ - 1) : ℝ) : EReal) := by
    have h := mul_pos hb hp
    apply (erealIntegral_congr (hZe.mono fun _ he ↦ ?_)).trans (hconst _)
    rw [he, isInadaUtility_log.utilityConjugate_eq h, inverseMarginal_log h, inv_mul_cancel₀ h.ne']
  have hvle (b : ℝ) (hb : 0 < b) :
      v b ≤ ((2 * (Real.log (b * (1 / 2))⁻¹ - 1) : ℝ) : EReal) :=
    (iInf₂_le Z hZD).trans_eq (hcost b hb)
  have hd := hκ.randomUtilityDuality_allDates_of_boundedInMeasure hS initial_observation_constant
    (bounded_terminal_wealth_allDates_without_pricing_law hp hl).1 hbound hμ hU
    (fun a ha ↦ (EReal.bot_lt_coe _).trans_le (hlower a ha))
    (fun b hb ↦ (hvle b hb).trans_lt (EReal.coe_lt_top _))
  have hvx : 0 < 2 / x := div_pos (by norm_num) hx
  have hup : u x ≤ ((2 * Real.log x : ℝ) : EReal) := calc
    u x ≤ v (2 / x) + ((x * (2 / x) : ℝ) : EReal) :=
      hCD.randomPrimalUtilityValue_le_add hU hx hvx
    _ ≤ ((2 * (Real.log ((2 / x) * (1 / 2))⁻¹ - 1) : ℝ) : EReal) +
          ((x * (2 / x) : ℝ) : EReal) := add_le_add (hvle _ hvx) le_rfl
    _ = ((2 * Real.log x : ℝ) : EReal) := by
      rw [← EReal.coe_add, show ((2 / x) * (1 / 2))⁻¹ = x by field_simp [hx.ne'],
        show x * (2 / x) = 2 by field_simp [hx.ne']]
      congr 1
      ring
  exact ⟨not_nonempty_marketLocalPricingLaws hp hl, hold_finances_twoDate hx,
    hup.antisymm (hlower x hx), (hd.1 x hx).2, fun y hy ↦ (hd.2.1 y hy).2.2⟩

/-- info: 'MathFinLib.Examples.StrictLocalDeflatorMarket.twoDateLogOptimum_without_pricing_law'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoDateLogOptimum_without_pricing_law

end MathFinLib.Examples.StrictLocalDeflatorMarket
