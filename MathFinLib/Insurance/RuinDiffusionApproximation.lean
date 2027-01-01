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

omit [IsProbabilityMeasure P] in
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


section Moments

variable {γ B : ℝ} {m : ℕ}

/-- Splitting helper: a constant shift on the lintegral side. -/
private lemma lintegral_ofReal_add_const {g : Ω → ℝ} (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (a + g ω) ∂P
      ≤ ENNReal.ofReal a + ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
  refine le_trans (lintegral_mono (f := fun ω ↦ ENNReal.ofReal (a + g ω))
      (g := fun ω ↦ ENNReal.ofReal a + ENNReal.ofReal (g ω))
      (fun ω ↦ ENNReal.ofReal_add_le)) ?_
  have h1 : ∫⁻ ω, (ENNReal.ofReal a + ENNReal.ofReal (g ω)) ∂P
      = ∫⁻ ω, ENNReal.ofReal a ∂P + ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
    lintegral_add_left (μ := P) (by fun_prop : Measurable (fun ω ↦ ENNReal.ofReal a))
      (fun ω ↦ ENNReal.ofReal (g ω))
  have h2 : ∫⁻ ω, ENNReal.ofReal a ∂P = ENNReal.ofReal a := by
    simp [lintegral_const]
  rw [h1, h2]

/-- Junk-free core of the level-zero moment hypothesis: the tilted square is lintegral-bounded
by `B` times the level-zero tail. -/
private lemma lintegral_tilted_sq_le (hmY : Measurable (Y 0)) (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) ∂P
      ≤ ENNReal.ofReal (B * P.real {ω | 0 < Y 0 ω}) := by
  have hzero : ∫⁻ ω in ({ω | 0 < Y 0 ω} : Set Ω)ᶜ,
      ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) ∂P = 0 := by
    have hae : (({ω | 0 < Y 0 ω} : Set Ω)ᶜ).indicator
        (fun ω ↦ ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)))
        =ᵐ[P] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hX0] with ω hX
      by_cases hω : Y 0 ω ≤ 0
      · have hy0 : Y 0 ω = 0 := le_antisymm hω hX
        rw [Set.indicator_of_mem (not_lt.2 hω)]
        simp [hy0]
      · rw [Set.indicator_of_notMem (show ω ∉ ({ω | 0 < Y 0 ω} : Set Ω)ᶜ from
          fun hc ↦ hc (not_le.1 hω))]
    rw [← lintegral_indicator
      (show MeasurableSet (({ω | 0 < Y 0 ω} : Set Ω)ᶜ) from
        (measurableSet_lt measurable_const hmY).compl)
      (f := fun ω ↦ ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m))),
      lintegral_congr_ae hae]
    simp
  have hsplit : ∫⁻ ω in ({ω | 0 < Y 0 ω} : Set Ω),
      ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) ∂P
      + ∫⁻ ω in ({ω | 0 < Y 0 ω} : Set Ω)ᶜ,
      ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) ∂P
      = ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) ∂P :=
    lintegral_add_compl (μ := P)
      (f := fun ω ↦ ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)))
      (measurableSet_lt measurable_const hmY)
  have h1 := hyp 0 le_rfl
  simp only [sub_zero] at h1
  rw [← hsplit, hzero, add_zero]
  exact h1

/-- The tilted second moment is integrable, and bounded by the level-zero bound. -/
private lemma moment_tilted_sq_le (hB : 0 ≤ B) (hmY : Measurable (Y 0)) (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    Integrable (fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) P ∧
      ∫ ω, (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m) ∂P
        ≤ B * P.real {ω | 0 < Y 0 ω} := by
  have hfpos : 0 ≤ᵐ[P] fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m) := by
    filter_upwards [hX0] with ω hX
    exact mul_nonneg (pow_nonneg hX 2) (Real.exp_nonneg _)
  have hbnd := lintegral_tilted_sq_le hmY hX0 hyp
  refine ⟨⟨(by fun_prop : Measurable
    (fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfpos).2 (lt_of_le_of_lt hbnd (by simp))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfpos (by fun_prop : AEStronglyMeasurable
      (fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt m)) P)]
  have key := (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hbnd (by simp)))
    ENNReal.ofReal_ne_top).mpr hbnd
  rwa [ENNReal.toReal_ofReal (mul_nonneg hB (measureReal_nonneg))] at key

/-- Junk-free square bound: the second moment is at most `1 + B` times the level-zero tail. -/
private lemma lintegral_sq_le (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hmY : Measurable (Y 0))
    (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2) ∂P
      ≤ ENNReal.ofReal (1 + B * P.real {ω | 0 < Y 0 ω}) := by
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal ((Y 0 ω) ^ 2)
      ≤ ENNReal.ofReal (1 + (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) := by
    filter_upwards [hX0] with ω hX
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (Y 0 ω) 1 with hY1 | hY1
    · have h3 : Y 0 ω * Y 0 ω ≤ Y 0 ω * 1 := mul_le_mul_of_nonneg_left hY1 hX
      have hy2 : (Y 0 ω) ^ 2 ≤ 1 := by
        have h1 : (Y 0 ω) ^ 2 = Y 0 ω * Y 0 ω := pow_two _
        linarith
      linarith [mul_nonneg (pow_nonneg hX 2)
        (Real.exp_nonneg (γ * Y 0 ω / Real.sqrt (m : ℝ)))]
    · have he1 : 1 ≤ Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)) :=
        Real.one_le_exp (div_nonneg (mul_nonneg hγ hX) (Real.sqrt_nonneg (m : ℝ)))
      linarith [mul_le_mul_of_nonneg_left he1 (pow_nonneg hX 2)]
  refine le_trans (lintegral_mono_ae hdom) ?_
  refine le_trans (lintegral_ofReal_add_const
    (g := fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) 1) ?_
  rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1)
    (mul_nonneg hB (measureReal_nonneg)), ENNReal.ofReal_one]
  gcongr
  exact lintegral_tilted_sq_le hmY hX0 hyp

/-- The square of the claim size is integrable. -/
private lemma moment_sq_le (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hmY : Measurable (Y 0))
    (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    Integrable (fun ω ↦ (Y 0 ω) ^ 2) P ∧
      ∫ ω, (Y 0 ω) ^ 2 ∂P ≤ 1 + B * P.real {ω | 0 < Y 0 ω} := by
  have hfpos : 0 ≤ᵐ[P] fun ω ↦ (Y 0 ω) ^ 2 := by
    filter_upwards [hX0] with ω hX
    exact pow_nonneg hX 2
  have hb := lintegral_sq_le hγ hB hmY hX0 hyp
  refine ⟨⟨(by fun_prop : Measurable (fun ω ↦ (Y 0 ω) ^ 2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfpos).2 (lt_of_le_of_lt hb (by simp))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfpos (by fun_prop : AEStronglyMeasurable
      (fun ω ↦ (Y 0 ω) ^ 2) P)]
  have key := (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hb (by simp)))
    ENNReal.ofReal_ne_top).mpr hb
  rwa [ENNReal.toReal_ofReal
    (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg hB (measureReal_nonneg)))] at key

/-- The claim size is integrable. -/
private lemma moment_first_le (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hmY : Measurable (Y 0))
    (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    Integrable (fun ω ↦ Y 0 ω) P ∧
      ∫ ω, Y 0 ω ∂P ≤ 2 + B * P.real {ω | 0 < Y 0 ω} := by
  have hfpos : 0 ≤ᵐ[P] fun ω ↦ Y 0 ω := by
    filter_upwards [hX0] with ω hX
    exact hX
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (Y 0 ω)
      ≤ ENNReal.ofReal (1 + (Y 0 ω) ^ 2) := by
    filter_upwards [hX0] with ω hX
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (Y 0 ω) 1 with hY1 | hY1
    · linarith [pow_nonneg hX 2]
    · have hsq2 : (Y 0 ω) ^ 2 = Y 0 ω * Y 0 ω := pow_two _
      have hge : Y 0 ω ≤ Y 0 ω * Y 0 ω := by nlinarith
      linarith
  have hb : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P
      ≤ ENNReal.ofReal (2 + B * P.real {ω | 0 < Y 0 ω}) := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P
        ≤ ENNReal.ofReal 1 + ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2) ∂P :=
      le_trans (lintegral_mono_ae hdom) (lintegral_ofReal_add_const
        (g := fun ω ↦ (Y 0 ω) ^ 2) 1)
    have h2 := lintegral_sq_le hγ hB hmY hX0 hyp
    have h3 : ENNReal.ofReal (2 + B * P.real {ω | 0 < Y 0 ω})
        = ENNReal.ofReal 1 + ENNReal.ofReal (1 + B * P.real {ω | 0 < Y 0 ω}) := by
      have hadd : (0:ℝ) ≤ 1 + B * P.real {ω | 0 < Y 0 ω} :=
        add_nonneg (by norm_num) (mul_nonneg hB (measureReal_nonneg))
      rw [show (2 + B * P.real {ω | 0 < Y 0 ω})
          = 1 + (1 + B * P.real {ω | 0 < Y 0 ω}) from by ring,
        ENNReal.ofReal_add (by norm_num) hadd]
    refine le_trans h1 ?_
    rw [h3]
    exact add_le_add (le_of_eq rfl) h2
  refine ⟨⟨(by fun_prop : Measurable (fun ω ↦ Y 0 ω)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfpos).2 (lt_of_le_of_lt hb (by simp))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfpos (by fun_prop : AEStronglyMeasurable
      (fun ω ↦ Y 0 ω) P)]
  have key := (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hb (by simp)))
    ENNReal.ofReal_ne_top).mpr hb
  rwa [ENNReal.toReal_ofReal
    (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hB (measureReal_nonneg)))] at key

/-- The scaled exponential is integrable for every coarser scaling. -/
private lemma integrable_exp_scaled (hγ : 0 ≤ γ) (hm0 : 0 < m) (hnm : m ≤ n)
    (hmY : Measurable (Y 0)) (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    Integrable (fun ω ↦ Real.exp (γ * Y 0 ω / Real.sqrt n)) P := by
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.2 hnm)
  have hsm0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm0)
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)))
      ≤ ENNReal.ofReal (Real.exp (γ / Real.sqrt (m : ℝ))
        + (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) := by
    filter_upwards [hX0] with ω hX
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (Y 0 ω) 1 with hY1 | hY1
    · have h0 : (0:ℝ) ≤ γ * Y 0 ω := mul_nonneg hγ hX
      have h1 : γ * Y 0 ω / Real.sqrt (n : ℝ) ≤ γ * Y 0 ω / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_left h0 hsm0 hsq
      have h2 : γ * Y 0 ω ≤ γ :=
        le_trans (mul_le_mul_of_nonneg_left hY1 hγ) (le_of_eq (mul_one γ))
      have h3 : γ * Y 0 ω / Real.sqrt (m : ℝ) ≤ γ / Real.sqrt (m : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (Real.sqrt_nonneg (m : ℝ)))
      have h4 : Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))
          ≤ Real.exp (γ / Real.sqrt (m : ℝ)) :=
        le_trans (Real.exp_le_exp.2 h1) (Real.exp_le_exp.2 h3)
      exact le_trans h4 (le_add_of_nonneg_right (mul_nonneg
        (pow_nonneg hX 2) (Real.exp_nonneg (γ * Y 0 ω / Real.sqrt (m : ℝ)))))
    · have hstep1 : Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))
          ≤ Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_left (mul_nonneg hγ hX) hsm0 hsq)
      have hY2 : (1 : ℝ) ≤ (Y 0 ω) ^ 2 := by
        have hsq2 : (Y 0 ω) ^ 2 = Y 0 ω * Y 0 ω := pow_two _
        nlinarith
      have hstep2 : Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))
          ≤ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) hY2
      refine le_trans hstep1 (le_trans hstep2
        (le_add_of_nonneg_left (Real.exp_nonneg (γ / Real.sqrt (m : ℝ)))))
  have hsum : ∫⁻ ω, ENNReal.ofReal (Real.exp (γ / Real.sqrt (m : ℝ))
        + (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) ∂P
      ≤ ENNReal.ofReal (Real.exp (γ / Real.sqrt (m : ℝ)))
        + ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) ∂P :=
    lintegral_ofReal_add_const
      (g := fun ω ↦ (Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))
      (Real.exp (γ / Real.sqrt (m : ℝ)))
  have hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))) ∂P < ∞ := by
    refine lt_of_le_of_lt (le_trans (lintegral_mono_ae hdom) hsum) ?_
    refine ENNReal.add_lt_top.2 ⟨?_,
      lt_of_le_of_lt (lintegral_tilted_sq_le hmY hX0 hyp) (by simp)⟩
    simp
  exact ⟨(by fun_prop : Measurable
    (fun ω ↦ Real.exp (γ * Y 0 ω / Real.sqrt n))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ Real.exp_nonneg _)).2 hfin⟩

/-- Tilted first moment: `Y e^{γY/√n}` is integrable and controlled by the first moment plus
the level-zero tilted constant, uniformly over coarser scalings. -/
private lemma moment_tilted_first_le (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hm0 : 0 < m) (hnm : m ≤ n)
    (hmY : Measurable (Y 0)) (hX0 : 0 ≤ᵐ[P] Y 0)
    (hyp : ∀ d : ℝ, 0 ≤ d →
      ∫⁻ ω, ENNReal.ofReal ((Y 0 ω - d) ^ 2 * Real.exp (γ * (Y 0 ω - d) / Real.sqrt m))
          ∂(P.restrict {ω | d < Y 0 ω})
        ≤ ENNReal.ofReal (B * P.real {ω | d < Y 0 ω})) :
    Integrable (fun ω ↦ Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt n)) P ∧
      ∫ ω, Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt n) ∂P
        ≤ (∫ ω, Y 0 ω ∂P) + γ / Real.sqrt (n : ℝ) * (B * P.real {ω | 0 < Y 0 ω}) := by
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.2 hnm)
  have hsm0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm0)
  have hn0 : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le hm0 hnm)
  have hYint := moment_first_le hγ hB hmY hX0 hyp
  have hfpos : 0 ≤ᵐ[P] fun ω ↦ Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt n) := by
    filter_upwards [hX0] with ω hX
    exact mul_nonneg hX (Real.exp_nonneg _)
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)))
      ≤ ENNReal.ofReal (Y 0 ω + γ / Real.sqrt (n : ℝ)
        * ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))) := by
    filter_upwards [hX0] with ω hX
    have hγY : 0 ≤ γ * Y 0 ω := mul_nonneg hγ hX
    have hE2 : Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))
        ≤ Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left hγY hsm0 hsq)
    have hE1 : Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) - 1
        ≤ (γ * Y 0 ω / Real.sqrt (n : ℝ)) * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) := by
      have hv0 : 0 < Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) := Real.exp_pos _
      have h2 : 1 - Real.exp (-(γ * Y 0 ω / Real.sqrt (n : ℝ)))
          ≤ γ * Y 0 ω / Real.sqrt (n : ℝ) := by
        linarith [Real.add_one_le_exp (-(γ * Y 0 ω / Real.sqrt (n : ℝ)))]
      have h5 : Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) - 1
          = (1 - Real.exp (-(γ * Y 0 ω / Real.sqrt (n : ℝ))))
            * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) := by
        rw [Real.exp_neg, sub_mul, inv_mul_cancel₀ hv0.ne']
        ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right h2 hv0.le
    have hrew : Y 0 ω * ((γ * Y 0 ω / Real.sqrt (n : ℝ))
          * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)))
        = γ / Real.sqrt (n : ℝ) * ((Y 0 ω) ^ 2
          * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))) := by
      field_simp [hn0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))
        = Y 0 ω + Y 0 ω * (Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) - 1) := by ring
    rw [hsplit]
    have h1' : Y 0 ω * (Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ)) - 1)
        ≤ γ / Real.sqrt (n : ℝ) * ((Y 0 ω) ^ 2
          * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))) := by
      have h1a := mul_le_mul_of_nonneg_left hE1 hX
      rw [hrew] at h1a
      exact h1a
    linarith [h1', mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hE2 (pow_nonneg hX 2))
      (div_nonneg hγ (Real.sqrt_nonneg (n : ℝ)))]
  have hbd : ∫⁻ ω, ENNReal.ofReal (Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt (n : ℝ))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P
        + ENNReal.ofReal (γ / Real.sqrt (n : ℝ))
          * ENNReal.ofReal (B * P.real {ω | 0 < Y 0 ω}) := by
    refine le_trans (lintegral_mono_ae hdom) ?_
    refine le_trans (lintegral_mono (f := fun ω ↦ ENNReal.ofReal
      (Y 0 ω + γ / Real.sqrt (n : ℝ) * ((Y 0 ω) ^ 2
        * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))))
      (g := fun ω ↦ ENNReal.ofReal (Y 0 ω) + ENNReal.ofReal (γ / Real.sqrt (n : ℝ)
        * ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))))
      (fun ω ↦ ENNReal.ofReal_add_le)) ?_
    refine le_trans (le_of_eq (lintegral_add_left (by fun_prop : Measurable
      (fun ω ↦ ENNReal.ofReal (Y 0 ω))) (fun ω ↦ ENNReal.ofReal (γ / Real.sqrt (n : ℝ)
        * ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))))))) ?_
    refine le_trans ?_ (le_refl _)
    have hint : ∫⁻ ω, ENNReal.ofReal (γ / Real.sqrt (n : ℝ)
          * ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))) ∂P
        = ENNReal.ofReal (γ / Real.sqrt (n : ℝ))
          * ∫⁻ ω, ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ))) ∂P := by
      simp only [ENNReal.ofReal_mul (div_nonneg hγ (Real.sqrt_nonneg (n : ℝ))),
        lintegral_const_mul (ENNReal.ofReal (γ / Real.sqrt (n : ℝ))) (by fun_prop : Measurable
          (fun ω ↦ ENNReal.ofReal ((Y 0 ω) ^ 2 * Real.exp (γ * Y 0 ω / Real.sqrt (m : ℝ)))))]
    rw [hint]
    gcongr
    exact lintegral_tilted_sq_le hmY hX0 hyp
  have hposY : 0 ≤ᵐ[P] (fun ω ↦ Y 0 ω) := by
    filter_upwards [hX0] with ω hX
    exact hX
  have hfin1 : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P < ∞ :=
    (hasFiniteIntegral_iff_ofReal hposY).1 hYint.1.2
  have hfin2 : ENNReal.ofReal (γ / Real.sqrt (n : ℝ))
        * ENNReal.ofReal (B * P.real {ω | 0 < Y 0 ω}) < ∞ := by
    have hE : ENNReal.ofReal (γ / Real.sqrt (n : ℝ))
          * ENNReal.ofReal (B * P.real {ω | 0 < Y 0 ω})
        = ENNReal.ofReal (γ / Real.sqrt (n : ℝ) * (B * P.real {ω | 0 < Y 0 ω})) :=
      (ENNReal.ofReal_mul (div_nonneg hγ (Real.sqrt_nonneg (n : ℝ)))).symm
    exact lt_of_le_of_lt (le_of_eq hE) (by simp)
  refine ⟨⟨(by fun_prop : Measurable
    (fun ω ↦ Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt n))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfpos).2
      (lt_of_le_of_lt hbd (ENNReal.add_lt_top.2 ⟨hfin1, hfin2⟩))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfpos (by fun_prop : AEStronglyMeasurable
      (fun ω ↦ Y 0 ω * Real.exp (γ * Y 0 ω / Real.sqrt n)) P)]
  have key := (ENNReal.toReal_le_toReal
    (ne_of_lt (lt_of_le_of_lt hbd (ENNReal.add_lt_top.2 ⟨hfin1, hfin2⟩)))
    (ENNReal.add_ne_top.2 ⟨ne_of_lt hfin1, ne_of_lt hfin2⟩)).mpr hbd
  rw [ENNReal.toReal_add (ne_of_lt hfin1) (ne_of_lt hfin2), ENNReal.toReal_mul,
    ← integral_eq_lintegral_of_nonneg_ae hposY (by fun_prop : AEStronglyMeasurable
      (fun ω ↦ Y 0 ω) P),
    ENNReal.toReal_ofReal (div_nonneg hγ (Real.sqrt_nonneg (n : ℝ))),
    ENNReal.toReal_ofReal (mul_nonneg hB (measureReal_nonneg))] at key
  exact key

end Moments

section ScaledLaw

variable {θ : ℝ} {n : ℕ}

/-- The claim-size tail of the scaled law `Y 0 / √n` is measurable. -/
private lemma scaledTailMeas (hmY : Measurable (Y 0)) :
    Measurable fun y ↦ P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := by
  have hprob : IsProbabilityMeasure (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable
      (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P)).2 inferInstance
  have hfm : Measurable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) :=
    (by fun_prop : Measurable (fun ω ↦ Y 0 ω * (Real.sqrt (n : ℝ))⁻¹))
  have hpre : ∀ y : ℝ, (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) ⁻¹' Ioi y
      = {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := fun y ↦ by
    ext ω
    simp [Set.mem_preimage, Set.mem_Ioi]
  have hfun : ∀ y : ℝ, (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))).real (Ioi y)
      = P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := by
    intro y
    rw [map_measureReal_apply hfm measurableSet_Ioi, hpre y]
  have h := measurable_measureReal_Ioi (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)))
  rw [show (fun y ↦ (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))).real (Ioi y))
      = fun y ↦ P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} from funext fun y ↦ hfun y] at h
  exact h

/-- **The scaled tail integrates to the scaled mean**: `∫₀^∞ P(Y 0 / √n > y) dy = 𝔼 Y 0 / √n`. -/
private lemma scaledTail_mass (hmY : Measurable (Y 0)) (hYi : Integrable (Y 0) P)
    (hY0 : 0 ≤ᵐ[P] Y 0) (hn : 0 < n) :
    ∫ y in Ioi (0:ℝ), P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)}
      = (∫ ω, Y 0 ω ∂P) / Real.sqrt (n : ℝ) := by
  have hprob : IsProbabilityMeasure (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable
      (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P)).2 inferInstance
  set ν : Measure ℝ := P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) with hν
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (by fun_prop : AEMeasurable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P)
      (measurableSet_le measurable_const measurable_id)).2
      (hY0.mono fun ω hω ↦ div_nonneg hω hs.le)
  have hYint : Integrable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P := hYi.div_const _
  have hmean : Integrable id ν :=
    (integrable_map_measure
      (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ)
        (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))))
      (by fun_prop : AEMeasurable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P)).2 hYint
  have hfm : Measurable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) :=
    (by fun_prop : Measurable (fun ω ↦ Y 0 ω * (Real.sqrt (n : ℝ))⁻¹))
  have hpre : ∀ y : ℝ, (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) ⁻¹' Ioi y
      = {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := fun y ↦ by
    ext ω
    simp [Set.mem_preimage, Set.mem_Ioi]
  have hfun : ∀ y : ℝ, (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))).real (Ioi y)
      = P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := by
    intro y
    rw [map_measureReal_apply hfm measurableSet_Ioi, hpre y]
  have hmapint : ∫ x, x ∂ν = ∫ ω, Y 0 ω / Real.sqrt (n : ℝ) ∂P :=
    integral_map (by fun_prop : AEMeasurable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P)
      (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ)
        (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))))
  have : ∫ y in Ioi (0:ℝ), P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)}
      = ∫ y in Ioi (0:ℝ), (P.map (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ))).real (Ioi y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [hfun y]
  rw [this, setIntegral_Ioi_measureReal_Ioi hνid hmean, hmapint,
    integral_div (Real.sqrt (n : ℝ)) (fun ω ↦ Y 0 ω)]

omit [IsProbabilityMeasure P] in
/-- **Tail translation**: integrating the scaled tail beyond `x` rescales the unscaled tail
integral beyond `√n x`. -/
private lemma scaledTail_Ioi (hn : 0 < n) (x : ℝ) :
    ∫ y in Ioi x, P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)}
      = (∫ y in Ioi (x * Real.sqrt (n : ℝ)), P.real {ω | y < Y 0 ω}) / Real.sqrt (n : ℝ) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hconv : (fun y ↦ P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)})
      = (fun y ↦ (fun t ↦ P.real {ω | t < Y 0 ω}) (y * Real.sqrt (n : ℝ))) := by
    funext y
    have hset : {ω | y < Y 0 ω / Real.sqrt (n : ℝ)}
        = {ω | y * Real.sqrt (n : ℝ) < Y 0 ω} :=
      Set.ext fun ω ↦ lt_div_iff₀ hs
    exact congrArg (Measure.real P) hset
  rw [hconv, integral_comp_mul_right_Ioi (fun t ↦ P.real {ω | t < Y 0 ω}) x hs, smul_eq_mul,
    inv_mul_eq_div]

/-- **The scaled renewal equation.** The scaled ruin probability solves the Cramér–Lundberg
renewal equation of the scaled model, with claim tail `P(Y 0 / √n > y)`, claim rate `n λ` and
premium `(√n + θ) λ 𝔼 Y 0`. -/
private lemma scaledRenewal (hθ : 0 < θ) (hn : 0 < n) (hN : IsPoissonProcess N rate P)
    (hr : 0 < rate) (hYm : ∀ k, Measurable (Y k)) (hY0 : ∀ k, 0 ≤ᵐ[P] Y k)
    (hYii : iIndepFun Y P) (hYd : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hYind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ Y k ω) P)
    (hYi2 : Integrable (Y 0) P) (hmu : 0 < ∫ ω, Y 0 ω ∂P) {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * (∫ ω, Y 0 ω ∂P)
      * P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus x ((Real.sqrt (n : ℝ) + θ) * (rate : ℝ)
          * ∫ ω, Y 0 ω ∂P) (fun t ω ↦ N ((n : ℝ≥0) * t) ω)
            (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ)) t ω < 0}
      = (n : ℝ≥0) * rate * (∫ y in (0)..x,
          P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (x - y) ((Real.sqrt (n : ℝ) + θ)
              * (rate : ℝ) * ∫ ω, Y 0 ω ∂P) (fun t ω ↦ N ((n : ℝ≥0) * t) ω)
                (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ)) t ω < 0}
            * P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)})
        + (n : ℝ≥0) * rate * ∫ y in Ioi x, P.real {ω | y < Y 0 ω / Real.sqrt (n : ℝ)} := by
  have hμ0 : 0 < ∫ ω, Y 0 ω / Real.sqrt (n : ℝ) ∂P := by
    rw [integral_div (Real.sqrt (n : ℝ)) (fun ω ↦ Y 0 ω)]
    exact div_pos hmu (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hnet : (n : ℝ≥0) * rate * ∫ ω, Y 0 ω / Real.sqrt (n : ℝ) ∂P
      < (Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * (∫ ω, Y 0 ω ∂P) := by
    have hsn : (0:ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hp : 0 < θ * ((rate : ℝ) * ∫ ω, Y 0 ω ∂P) :=
      mul_pos hθ (mul_pos (NNReal.coe_pos.2 hr) hmu)
    have hco : ((n : ℝ≥0) : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (NNReal.coe_natCast n).trans (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have hL : ((n : ℝ≥0) : ℝ) * (rate : ℝ) * ((∫ ω, Y 0 ω ∂P) / Real.sqrt (n : ℝ))
        = Real.sqrt (n : ℝ) * ((rate : ℝ) * (∫ ω, Y 0 ω ∂P)) := by
      rw [hco]
      field_simp [hsn.ne']
    have hsplit : (Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * (∫ ω, Y 0 ω ∂P)
        = Real.sqrt (n : ℝ) * ((rate : ℝ) * ∫ ω, Y 0 ω ∂P)
          + θ * ((rate : ℝ) * ∫ ω, Y 0 ω ∂P) := by
      rw [add_mul, add_mul, mul_assoc, mul_assoc]
    rw [integral_div (Real.sqrt (n : ℝ)) (fun ω ↦ Y 0 ω), hL, hsplit]
    exact lt_add_of_pos_right _ hp
  have hnp : 0 < (n : ℝ≥0) * rate :=
    mul_pos (by exact_mod_cast hn : (0:ℝ≥0) < (n : ℝ≥0)) hr
  have hspeed := isPoissonProcess_speedUp hN n
  have hX0s : ∀ k, 0 ≤ᵐ[P] (fun ω ↦ Y k ω / Real.sqrt (n : ℝ)) := fun k ↦
    (hY0 k).mono fun ω hω ↦ div_nonneg hω (le_of_lt (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
  have hms : ∀ k, Measurable (fun ω ↦ Y k ω / Real.sqrt (n : ℝ)) := fun k ↦
    (by fun_prop : Measurable (fun ω ↦ Y k ω * (Real.sqrt (n : ℝ))⁻¹))
  have hii : iIndepFun (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ)) P :=
    hYii.comp (fun _ ↦ fun z ↦ z / Real.sqrt (n : ℝ)) (fun _ ↦
      (by fun_prop : Measurable (fun z ↦ z * (Real.sqrt (n : ℝ))⁻¹)))
  have hdd : ∀ k, IdentDistrib (fun ω ↦ Y k ω / Real.sqrt (n : ℝ))
      (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P P :=
    fun k ↦ (hYd k).comp
      (by fun_prop : Measurable (fun z ↦ z * (Real.sqrt (n : ℝ))⁻¹))
  have hinds : IndepFun (fun ω t ↦ N ((n : ℝ≥0) * t) ω)
      (fun ω k ↦ Y k ω / Real.sqrt (n : ℝ)) P :=
    hYind.comp (φ := fun N' : ℝ≥0 → ℕ ↦ fun t ↦ N' ((n : ℝ≥0) * t))
      (ψ := fun Y' : ℕ → ℝ ↦ fun k ↦ Y' k / Real.sqrt (n : ℝ))
      (by fun_prop) (by fun_prop)
  have hXi2 : Integrable (fun ω ↦ Y 0 ω / Real.sqrt (n : ℝ)) P := hYi2.div_const _
  have hrr := @ruin_renewal Ω mΩ P _ (fun t ω ↦ N ((n : ℝ≥0) * t) ω) ((n : ℝ≥0) * rate)
    hspeed hnp (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ))
    ((Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * ∫ ω, Y 0 ω ∂P)
    hX0s hms hii hdd hinds hXi2 hμ0 hnet x hx
  exact hrr

end ScaledLaw



end MathFinLib.IsPoissonProcess
