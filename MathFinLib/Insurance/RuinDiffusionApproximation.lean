/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.PollaczekKhinchine

/-!
# The diffusion approximation of the ruin probability, with its rate

Claims `Y k ≥ 0` of mean `μ > 0` and second moment `s₂` arrive at the times of a Poisson process
of rate `λ` against a premium rate `c = (1 + θ) λ μ`, `θ > 0`. The scaled model of order `n`
charges the claims `Y k / √n` at the times of `t ↦ N (n • t)` (a Poisson process of rate `n λ`)
against the premium rate `(√n + θ) λ μ`, and `scaledRuinProb θ n x` is its ruin probability from
initial capital `x`. Its decay rate is `γ = 2 θ μ / s₂`: as `n` grows, `ψₙ(x)` tends to
`exp(−γ x)` uniformly in `x ≥ 0`, at the rate `1 / √n`: there is `C > 0` with
`|ψₙ(x) − exp(−γ x)| ≤ C / √n` for all large `n` and every `x ≥ 0`, whenever for some `m` the
conditional moments `𝔼[(Y − d)² exp(γ(Y − d)/√m) | Y > d]` are bounded in `d ≥ 0`.

The proof compares `ψₙ` with explicit sub- and supersolutions of its renewal equation
(`IsPoissonProcess.ruin_renewal`). The lower bound `ψₙ(x) ≥ (1 − δ/√n) exp(−γ x)` reads the
equation at a subsolution whose deficit `D(d)` is decreasing with non-negative limits at `0` and
`∞`; the limit at infinity rests on the exact cancellation `γ s₂ / 2 = θ μ`. The upper bound takes
a scaled adjustment coefficient `Rₙ` within `O(1/√n)` of `γ` — the scaled Cramér equation has a
root there because `fₙ(γ)` is of order `1/√n` and positive while `fₙ' ≥ θ λ μ / 2` near `γ` —
applies Lundberg's bound at it, and bounds `supₓ (e^{−Rₙx} − e^{−γx})` by the integral comparison
`(e^{ux} − 1)/u ≤ (e^{γx} − 1)/γ` for `u ≤ γ`.

## Main definitions

* `MathFinLib.IsPoissonProcess.scaledRuinProb θ n x`: the ruin probability of the `n`-th scaled
  model.

## Main results

* `MathFinLib.IsPoissonProcess.ruinDiffusionApproximation`: the rate theorem.

## References

* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], Lemma 2.1, Propositions 4.1 and 4.2,
  Theorem 4.1
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

diffusion approximation, ruin probability, Cramér–Lundberg model, renewal equation, Lundberg
bound, rate of convergence, MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib.IsPoissonProcess

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} {Y : ℕ → Ω → ℝ}

/-- **The ruin probability of the scaled model.** Claims `Y k / √n` arrive at the times of
`t ↦ N (n • t)` (a Poisson process of rate `n λ` when `N` is one of rate `λ`), against the
premium rate `(√n + θ) λ 𝔼 Y₀`. `scaledRuinProb θ n x` is the probability that this surplus ever
falls below `0` from initial capital `x`. -/
noncomputable def scaledRuinProb (θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | ∃ t : ℝ≥0,
    cramerLundbergSurplus x ((Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * ∫ ω, Y 0 ω ∂P)
      (fun t ω ↦ N ((n : ℝ≥0) * t) ω) (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ)) t ω < 0}

/-- A Poisson process of rate `λ`, read at `n`-fold time scale, is a Poisson process of rate
`n λ`. -/
private lemma isPoissonProcess_speedUp (hN : IsPoissonProcess N rate P) (n : ℕ) :
    IsPoissonProcess (fun t ω ↦ N ((n : ℝ≥0) * t) ω) ((n : ℝ≥0) * rate) P := by
  have hmul : ∀ t' t : ℝ≥0, t' ≤ t → (n : ℝ≥0) * t' ≤ (n : ℝ≥0) * t := fun _ _ h ↦ by gcongr
  constructor
  · exact fun t ↦ (hN.measurable _).comp (by fun_prop)
  · exact fun ω ↦ by simpa using hN.zero ω
  · exact fun ω ↦ (hN.mono ω).comp fun _ _ h ↦ hmul _ _ h
  · intro ω t
    have hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ (n : ℝ≥0) * s) (Ici t) t := by
      fun_prop
    exact (hN.rightCont ω ((n : ℝ≥0) * t)).comp hcont fun s hs ↦
      mem_Ici.2 (hmul t s (mem_Ici.mp hs))
  · intro k t ht
    exact hN.indepIncrements k (fun i ↦ (n : ℝ≥0) * t i) (fun i j h ↦ hmul _ _ (ht h))
  · intro s t hst
    have hns : (n : ℝ≥0) * s ≤ (n : ℝ≥0) * t := hmul s t hst
    rw [hN.map_increment hns]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast [NNReal.coe_mul, NNReal.coe_sub hns, NNReal.coe_sub hst]
    ring

/-! ### The comparison engine

The renewal equation `c f = λ (∫₀ˣ f (x−y) S y dy + ∫ₓ^∞ S)` with a kernel `S` of total mass
`m₀` and `λ m₀ < c` admits a comparison principle: a bounded measurable subsolution lies below
its unique bounded solution, and a supersolution above it. The proof iterates the equation; the
kernel mass `λ m₀ / c < 1` makes the iterates contract to the solution. -/

section Engine

variable {c lam : ℝ}

/-- Subsolutions lie below the solution of the renewal equation. -/
private lemma ruin_ge_of_subsolution {S ψ u : ℝ → ℝ} {m₀ Bu : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hSmeas : Measurable S) (hS0 : ∀ y, 0 ≤ y → 0 ≤ S y)
    (hSb : ∀ y, 0 ≤ y → S y ≤ 1) (hSi : IntegrableOn S (Ioi (0:ℝ)))
    (hSm : ∫ y in Ioi (0:ℝ), S y = m₀)
    (hψmeas : Measurable ψ) (hψb : ∀ x, 0 ≤ x → |ψ x| ≤ 1)
    (hψeq : ∀ x, 0 ≤ x → c * ψ x
      = lam * (∫ y in (0)..x, ψ (x - y) * S y) + lam * ∫ y in Ioi x, S y)
    (humeas : Measurable u) (hub : ∀ x, 0 ≤ x → |u x| ≤ Bu)
    (hsub : ∀ x, 0 ≤ x → c * u x
      ≤ lam * (∫ y in (0)..x, u (x - y) * S y) + lam * ∫ y in Ioi x, S y)
    (hmass : lam * m₀ < c) {x : ℝ} (hx : 0 ≤ x) : u x ≤ ψ x := by
  set a := lam / c with ha
  have ha0 : 0 ≤ a := div_nonneg hlam.le hc.le
  have hrho1 : a * m₀ < 1 := by
    rw [ha, div_mul_eq_mul_div]
    exact (div_lt_one hc).2 hmass
  set A : (ℝ → ℝ) → ℝ → ℝ := fun f v ↦ a * ∫ y in (0)..v, f (v - y) * S y with hA
  set g : ℝ → ℝ := fun v ↦ a * ∫ y in Ioi v, S y with hg
  have hSint (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable S volume 0 v := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ 1) intervalIntegrable_const
      hSmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hv] at hy
    change ‖S y‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 y (by linarith [hy.1]))]
    exact hSb y (by linarith [hy.1])
  have hint (f : ℝ → ℝ) (hf : Measurable f) (Bf : ℝ) (hBf : ∀ y, 0 ≤ y → |f y| ≤ Bf)
      (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable (fun y ↦ f (v - y) * S y) volume 0 v := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Bf) intervalIntegrable_const
      ((hf.comp (measurable_const_sub v)).mul hSmeas).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hv] at hy
    change ‖f (v - y) * S y‖ ≤ Bf
    rw [norm_mul, Real.norm_of_nonneg (hS0 y (by linarith [hy.1]))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hSb y (by linarith [hy.1]))).trans
      (hBf _ (by linarith [hy.2]))
  have hAmono (f h : ℝ → ℝ) (hmf : Measurable f) (hmh : Measurable h) (Bf Bh : ℝ)
      (hf : ∀ y, 0 ≤ y → |f y| ≤ Bf) (hh : ∀ y, 0 ≤ y → |h y| ≤ Bh)
      (hfh : ∀ y, 0 ≤ y → f y ≤ h y) (v : ℝ) (hv : 0 ≤ v) :
      A f v ≤ A h v := by
    have hbound : ∀ x ∈ Icc 0 v, f (v - x) * S x ≤ h (v - x) * S x := by
      intro x hx
      have hx0 : 0 ≤ v - x := by linarith [hx.2]
      exact mul_le_mul_of_nonneg_right (hfh _ hx0) (hS0 x (by linarith [hx.1]))
    simp only [hA]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hv (hint f hmf Bf hf v hv)
        (hint h hmh Bh hh v hv) hbound) ha0
  have hAsplit (f : ℝ → ℝ) (hf : Measurable f) (Bf : ℝ) (hBf : ∀ y, 0 ≤ y → |f y| ≤ Bf)
      (j : ℝ) (v : ℝ) (hv : 0 ≤ v) :
      A (fun y ↦ f y + j) v = A f v + j * (a * ∫ y in (0)..v, S y) := by
    simp only [hA]
    have hi1 : IntervalIntegrable (fun y ↦ f (v - y) * S y) volume 0 v :=
      hint f hf Bf hBf v hv
    have hi2 : IntervalIntegrable (fun y ↦ j * S y) volume 0 v :=
      hint (fun _ ↦ j) measurable_const |j| (fun _ _ ↦ le_rfl) v hv
    have hsplit : (fun y ↦ (f (v - y) + j) * S y)
        = fun y ↦ f (v - y) * S y + j * S y := by
      funext y; ring
    rw [hsplit, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul j]
    ring
  have hSle (v : ℝ) (hv : 0 ≤ v) : ∫ y in (0)..v, S y ≤ m₀ := by
    have h1 := intervalIntegral.integral_interval_add_Ioi (f := S) (μ := volume)
      (a := 0) (b := v) hSi (hSi.mono_set (Ioi_subset_Ioi hv))
    rw [hSm] at h1
    have h3 : 0 ≤ ∫ y in Ioi v, S y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        hS0 y (by have hyy : v < y := hy; linarith [hv, hyy])
    linarith
  have hSm0 : 0 ≤ m₀ := by
    rw [← hSm]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      hS0 y (by have hyy : (0:ℝ) < y := hy; linarith [hyy])
  have hψfix (v : ℝ) (hv : 0 ≤ v) : ψ v = A ψ v + g v := by
    have h := hψeq v hv
    simp only [hA, hg, ha] at h ⊢
    have h1 : ψ v
        = (lam * (∫ y in (0)..v, ψ (v - y) * S y) + lam * ∫ y in Ioi v, S y) / c := by
      rw [eq_div_iff hc.ne', mul_comm]
      exact h
    rw [h1]
    ring
  have husub (v : ℝ) (hv : 0 ≤ v) : u v ≤ A u v + g v := by
    have h := hsub v hv
    simp only [hA, hg, ha]
    have h2 : u v * c ≤ lam * (∫ y in (0)..v, u (v - y) * S y)
        + lam * (∫ y in Ioi v, S y) := by
      rw [mul_comm]
      exact h
    have h3 : lam / c * (∫ y in (0)..v, u (v - y) * S y)
        + lam / c * (∫ y in Ioi v, S y)
        = (lam * (∫ y in (0)..v, u (v - y) * S y) + lam * (∫ y in Ioi v, S y)) / c := by
      field_simp
    rw [h3]
    exact (le_div_iff₀ hc).mpr h2
  have main : ∀ k : ℕ, ∀ v : ℝ, 0 ≤ v → u v ≤ ψ v + (a * m₀) ^ k * (Bu + 1) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hu2 : u v ≤ Bu := le_trans (le_abs_self _) (hub v hv)
      have hψ2 : -1 ≤ ψ v := (abs_le.1 (hψb v hv)).1
      rw [pow_zero]
      linarith
    | succ k ih =>
      intro v hv
      have h1 : u v ≤ A u v + g v := husub v hv
      have hb : ∀ y, 0 ≤ y → |ψ y + (a * m₀) ^ k * (Bu + 1)| ≤ 1 + |(a * m₀) ^ k * (Bu + 1)| :=
        fun y hy ↦ by
          have h11 := (abs_le.1 (hψb y hy)).1
          have h12 := (abs_le.1 (hψb y hy)).2
          have hj := le_abs_self ((a * m₀) ^ k * (Bu + 1))
          have hjn := le_abs_self (Neg.neg ((a * m₀) ^ k * (Bu + 1)))
          rw [abs_neg] at hjn
          exact abs_le.2 ⟨by linarith, by linarith⟩
      have h2a := hAmono u (fun y ↦ ψ y + (a * m₀) ^ k * (Bu + 1)) humeas
        (hψmeas.add measurable_const) Bu (1 + |(a * m₀) ^ k * (Bu + 1)|) hub hb ih v hv
      rw [hAsplit ψ hψmeas 1 hψb ((a * m₀) ^ k * (Bu + 1)) v hv] at h2a
      have he1 : 0 ≤ (a * m₀) ^ k * (Bu + 1) :=
        mul_nonneg (pow_nonneg (mul_nonneg ha0 hSm0) k)
          (by linarith [(abs_nonneg (u v)).trans (hub v hv)])
      have h5 : (a * m₀) ^ k * (Bu + 1) * (a * ∫ y in (0)..v, S y)
          ≤ (a * m₀) ^ (k + 1) * (Bu + 1) := by
        have h5' : (a * m₀) ^ k * (Bu + 1) * (a * ∫ y in (0)..v, S y)
            ≤ (a * m₀) ^ k * (Bu + 1) * (a * m₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSle v hv) ha0) he1
        have hrw : (a * m₀) ^ k * (Bu + 1) * (a * m₀) = (a * m₀) ^ (k + 1) * (Bu + 1) := by
          rw [pow_succ]; ring
        linarith [h5', hrw]
      linarith [h1, h2a, h5, hψfix v hv]
  have hconv : Tendsto (fun k : ℕ ↦ (a * m₀) ^ k * (Bu + 1)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha0 hSm0) hrho1
    simpa using hpow.mul_const (Bu + 1)
  have hlim : u x - ψ x ≤ 0 := by
    by_contra hpos
    have hε : 0 < u x - ψ x := lt_of_not_ge hpos
    have hev := hconv.eventually (Iio_mem_nhds hε)
    obtain ⟨k, hk1⟩ := Filter.eventually_atTop.1 hev
    have hkb := mem_Iio.mp (hk1 k (le_refl k))
    have := main k x hx
    linarith
  linarith

/-- Supersolutions lie above the solution of the renewal equation. -/
private lemma ruin_le_of_supersolution {S ψ u : ℝ → ℝ} {m₀ Bu : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hSmeas : Measurable S) (hS0 : ∀ y, 0 ≤ y → 0 ≤ S y)
    (hSb : ∀ y, 0 ≤ y → S y ≤ 1) (hSi : IntegrableOn S (Ioi (0:ℝ)))
    (hSm : ∫ y in Ioi (0:ℝ), S y = m₀)
    (hψmeas : Measurable ψ) (hψb : ∀ x, 0 ≤ x → |ψ x| ≤ 1)
    (hψeq : ∀ x, 0 ≤ x → c * ψ x
      = lam * (∫ y in (0)..x, ψ (x - y) * S y) + lam * ∫ y in Ioi x, S y)
    (humeas : Measurable u) (hub : ∀ x, 0 ≤ x → |u x| ≤ Bu)
    (hsup : ∀ x, 0 ≤ x → lam * (∫ y in (0)..x, u (x - y) * S y) + lam * ∫ y in Ioi x, S y
      ≤ c * u x)
    (hmass : lam * m₀ < c) {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ u x := by
  set a := lam / c with ha
  have ha0 : 0 ≤ a := div_nonneg hlam.le hc.le
  have hrho1 : a * m₀ < 1 := by
    rw [ha, div_mul_eq_mul_div]
    exact (div_lt_one hc).2 hmass
  set A : (ℝ → ℝ) → ℝ → ℝ := fun f v ↦ a * ∫ y in (0)..v, f (v - y) * S y with hA
  set g : ℝ → ℝ := fun v ↦ a * ∫ y in Ioi v, S y with hg
  have hSint (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable S volume 0 v := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ 1) intervalIntegrable_const
      hSmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hv] at hy
    change ‖S y‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 y (by linarith [hy.1]))]
    exact hSb y (by linarith [hy.1])
  have hint (f : ℝ → ℝ) (hf : Measurable f) (Bf : ℝ) (hBf : ∀ y, 0 ≤ y → |f y| ≤ Bf)
      (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable (fun y ↦ f (v - y) * S y) volume 0 v := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Bf) intervalIntegrable_const
      ((hf.comp (measurable_const_sub v)).mul hSmeas).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hv] at hy
    change ‖f (v - y) * S y‖ ≤ Bf
    rw [norm_mul, Real.norm_of_nonneg (hS0 y (by linarith [hy.1]))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hSb y (by linarith [hy.1]))).trans
      (hBf _ (by linarith [hy.2]))
  have hAmono (f h : ℝ → ℝ) (hmf : Measurable f) (hmh : Measurable h) (Bf Bh : ℝ)
      (hf : ∀ y, 0 ≤ y → |f y| ≤ Bf) (hh : ∀ y, 0 ≤ y → |h y| ≤ Bh)
      (hfh : ∀ y, 0 ≤ y → f y ≤ h y) (v : ℝ) (hv : 0 ≤ v) :
      A f v ≤ A h v := by
    have hbound : ∀ x ∈ Icc 0 v, f (v - x) * S x ≤ h (v - x) * S x := by
      intro x hx
      have hx0 : 0 ≤ v - x := by linarith [hx.2]
      exact mul_le_mul_of_nonneg_right (hfh _ hx0) (hS0 x (by linarith [hx.1]))
    simp only [hA]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hv (hint f hmf Bf hf v hv)
        (hint h hmh Bh hh v hv) hbound) ha0
  have hAsplit (f : ℝ → ℝ) (hf : Measurable f) (Bf : ℝ) (hBf : ∀ y, 0 ≤ y → |f y| ≤ Bf)
      (j : ℝ) (v : ℝ) (hv : 0 ≤ v) :
      A (fun y ↦ f y + j) v = A f v + j * (a * ∫ y in (0)..v, S y) := by
    simp only [hA]
    have hi1 : IntervalIntegrable (fun y ↦ f (v - y) * S y) volume 0 v :=
      hint f hf Bf hBf v hv
    have hi2 : IntervalIntegrable (fun y ↦ j * S y) volume 0 v :=
      hint (fun _ ↦ j) measurable_const |j| (fun _ _ ↦ le_rfl) v hv
    have hsplit : (fun y ↦ (f (v - y) + j) * S y)
        = fun y ↦ f (v - y) * S y + j * S y := by
      funext y; ring
    rw [hsplit, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul j]
    ring
  have hSle (v : ℝ) (hv : 0 ≤ v) : ∫ y in (0)..v, S y ≤ m₀ := by
    have h1 := intervalIntegral.integral_interval_add_Ioi (f := S) (μ := volume)
      (a := 0) (b := v) hSi (hSi.mono_set (Ioi_subset_Ioi hv))
    rw [hSm] at h1
    have h3 : 0 ≤ ∫ y in Ioi v, S y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        hS0 y (by have hyy : v < y := hy; linarith [hv, hyy])
    linarith
  have hSm0 : 0 ≤ m₀ := by
    rw [← hSm]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      hS0 y (by have hyy : (0:ℝ) < y := hy; linarith [hyy])
  have hψfix (v : ℝ) (hv : 0 ≤ v) : ψ v = A ψ v + g v := by
    have h := hψeq v hv
    simp only [hA, hg, ha] at h ⊢
    have h1 : ψ v
        = (lam * (∫ y in (0)..v, ψ (v - y) * S y) + lam * ∫ y in Ioi v, S y) / c := by
      rw [eq_div_iff hc.ne', mul_comm]
      exact h
    rw [h1]
    ring
  have husuper (v : ℝ) (hv : 0 ≤ v) : A u v + g v ≤ u v := by
    have h := hsup v hv
    simp only [hA, hg, ha]
    have h2 : lam * (∫ y in (0)..v, u (v - y) * S y) + lam * (∫ y in Ioi v, S y)
        ≤ u v * c := by
      rw [mul_comm (u v) c]
      exact h
    have h3 : lam / c * (∫ y in (0)..v, u (v - y) * S y)
        + lam / c * (∫ y in Ioi v, S y)
        = (lam * (∫ y in (0)..v, u (v - y) * S y) + lam * (∫ y in Ioi v, S y)) / c := by
      field_simp
    rw [h3]
    exact (div_le_iff₀ hc).2 h2
  have main : ∀ k : ℕ, ∀ v : ℝ, 0 ≤ v → ψ v ≤ u v + (a * m₀) ^ k * (Bu + 1) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hu2 : -Bu ≤ u v := (abs_le.1 (hub v hv)).1
      have hψ2 : ψ v ≤ 1 := (abs_le.1 (hψb v hv)).2
      rw [pow_zero]
      linarith
    | succ k ih =>
      intro v hv
      have h1 : A u v + g v ≤ u v := husuper v hv
      have hb : ∀ y, 0 ≤ y → |ψ y + (a * m₀) ^ k * (Bu + 1)| ≤ 1 + |(a * m₀) ^ k * (Bu + 1)| :=
        fun y hy ↦ by
          have h11 := (abs_le.1 (hψb y hy)).1
          have h12 := (abs_le.1 (hψb y hy)).2
          have hj := le_abs_self ((a * m₀) ^ k * (Bu + 1))
          have hjn := le_abs_self (Neg.neg ((a * m₀) ^ k * (Bu + 1)))
          rw [abs_neg] at hjn
          exact abs_le.2 ⟨by linarith, by linarith⟩
      have hb2 : ∀ y, 0 ≤ y →
          |u y + (a * m₀) ^ k * (Bu + 1)| ≤ Bu + |(a * m₀) ^ k * (Bu + 1)| := fun y hy ↦ by
          have hu1 := (abs_le.1 (hub y hy)).1
          have hu2 := (abs_le.1 (hub y hy)).2
          have hj := le_abs_self ((a * m₀) ^ k * (Bu + 1))
          have hjn := le_abs_self (Neg.neg ((a * m₀) ^ k * (Bu + 1)))
          rw [abs_neg] at hjn
          exact abs_le.2 ⟨by linarith, by linarith⟩
      have h2a := hAmono ψ (fun y ↦ u y + (a * m₀) ^ k * (Bu + 1)) hψmeas
        (humeas.add measurable_const) 1 (Bu + |(a * m₀) ^ k * (Bu + 1)|) hψb hb2 ih v hv
      rw [hAsplit u humeas Bu hub ((a * m₀) ^ k * (Bu + 1)) v hv] at h2a
      have he1 : 0 ≤ (a * m₀) ^ k * (Bu + 1) :=
        mul_nonneg (pow_nonneg (mul_nonneg ha0 hSm0) k)
          (by linarith [(abs_nonneg (u v)).trans (hub v hv)])
      have h5 : (a * m₀) ^ k * (Bu + 1) * (a * ∫ y in (0)..v, S y)
          ≤ (a * m₀) ^ (k + 1) * (Bu + 1) := by
        have h5' : (a * m₀) ^ k * (Bu + 1) * (a * ∫ y in (0)..v, S y)
            ≤ (a * m₀) ^ k * (Bu + 1) * (a * m₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSle v hv) ha0) he1
        have hrw : (a * m₀) ^ k * (Bu + 1) * (a * m₀) = (a * m₀) ^ (k + 1) * (Bu + 1) := by
          rw [pow_succ]; ring
        linarith [h5', hrw]
      linarith [h1, h2a, h5, hψfix v hv]
  have hconv : Tendsto (fun k : ℕ ↦ (a * m₀) ^ k * (Bu + 1)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha0 hSm0) hrho1
    simpa using hpow.mul_const (Bu + 1)
  have hlim : ψ x - u x ≤ 0 := by
    by_contra hpos
    have hε : 0 < ψ x - u x := lt_of_not_ge hpos
    have hev := hconv.eventually (Iio_mem_nhds hε)
    obtain ⟨k, hk1⟩ := Filter.eventually_atTop.1 hev
    have hkb : (a * m₀) ^ k * (Bu + 1) < ψ x - u x := hk1 k (le_refl k)
    have hmain := main k x hx
    linarith
  linarith

end Engine

end MathFinLib.IsPoissonProcess