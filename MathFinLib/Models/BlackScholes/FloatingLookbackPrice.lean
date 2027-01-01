/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Contracts.Instruments.Lookback
public import MathFinLib.Models.BlackScholes.BarrierClaimPrice
public import MathFinLib.Models.BlackScholes.ContinuousLookbackPricing
public import MathFinLib.Models.BlackScholes.PriceLimits
public import MathFinLib.Models.BlackScholes.StrikeGreeks
public import MathFinLib.Models.Credit.BlackCox

/-!
# The Black–Scholes price of the floating-strike lookback call

Let `S_t = S e^{(b − σ²/2)t + σ W_t}` be the Black–Scholes asset with carry `b ≠ 0` and
`σ > 0`, let `T > 0`, and let `0 < m ≤ S` be the lowest price recorded so far. The call that pays
`S_T − min(m, inf_{t ≤ T} S_t)` is worth the closed form of Goldman, Sosin and Gatto, in the
cost-of-carry form
`lookbackFloatingFormula` (`Models/BlackScholes/ContinuousLookbackPricing.lean`). The value is
derived here from the law of the running minimum.

For `0 < x < S` the asset goes below `x` by time `T` with probability
`Φ(−d₂(S, x)) + (x/S)^{2b/σ² − 1} Φ(d₂(x, S))`, the Black–Cox first-passage probability
(`prob_exists_pathAssets_lt_eq_blackCoxPD`). The expected lowest price is `m` less the integral of
this probability over `0 < x < m`. The first term integrates to the undiscounted Black–Scholes put
struck at `m`, because `Φ(−d₂)`, discounted, is the strike derivative of that put. The second
integrates by parts, which is where the factor `σ²/(2b)` and the condition `b ≠ 0` come from.

In the market, for a Brownian driver all of whose paths are continuous, the price is the same under
every pricing measure up to a horizon `U ≥ T`, with any constant dividend yield `q ≠ r`.

## Main results

* `integral_lowest_gbm`: the expected lowest price.
* `value_floatingLookbackCall`: the value of the lookback call is `lookbackFloatingFormula`.
* `price_exDividend_floatingLookbackCall_of_isPricingMeasure`: for continuous paths, its market
  price with a dividend yield, under every pricing measure up to a horizon `U ≥ T`.
* `price_floatingLookbackCall_of_isPricingMeasure`: the case without dividends.

## References

* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path dependent options: 'Buy at the low,
  sell at the high'*][GoldmanSosinGatto1979]
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], ch. 4,
  'Floating-Strike Lookback Options'

## Tags

lookback option, floating strike, running minimum, layer-cake formula, closed form, pricing measure,
MSC 91G20, MSC 60J65, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory ItoIntegralL2 Filter Topology
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ω → ℝ}

/-- Swapping the spot and the strike and reversing the carry turns `−d₁` into `d₂`. -/
private theorem neg_bsd1_eq (S x b : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    -bsd1 S x b σ T = bsd2 x S (-b) σ T := by
  rw [bsd2_eq hσ hT, bsd1, ← inv_div x S, Real.log_inv]
  ring

/-- Swapping the spot and the strike and reversing the carry turns `−d₂` into `d₁`. -/
private theorem neg_bsd2_eq (S x b : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    -bsd2 S x b σ T = bsd1 x S (-b) σ T := by
  rw [bsd2_eq hσ hT, bsd1, ← inv_div x S, Real.log_inv]
  ring

/-! ### The law of the running minimum -/

/-- The law of the running minimum of the asset: the Black–Cox first-passage probability of a
constant barrier `x`, with the reflection factor as a power of `x/S`. -/
private theorem measureReal_exists_gbmValue_lt (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S x σ : ℝ} (b : ℝ) (hx : 0 < x) (hxS : x < S) (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) :
    Q.real {ω | ∃ t ≤ T, gbmValue S b σ t (W t ω) < x} =
      Phi (-bsd2 S x b σ T) + (x / S) ^ (2 * b / σ ^ 2 - 1) * Phi (bsd2 x S b σ T) := by
  have hS : 0 < S := hx.trans hxS
  have h := prob_exists_pathAssets_lt_eq_blackCoxPD hB hW (m := b) (γ := 0) hT.ne' hσ hx hxS
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  refine h.trans ?_
  rw [blackCoxPD, kmvPD, kmvDistanceToDefault_eq_bsd2 _ _ _ _ _ hS hx,
    barrierReflection_eq_rpow _ (div_pos hx hS)]
  congr 3
  field_simp

/-! ### The integral of the law over the levels -/

/-- The reflected density: `(x/S)^{2b/σ²} φ(d₂(x, S)) = e^{bT} φ(d₁(S, x))`. -/
private theorem rpow_mul_gaussianPDFReal_bsd2 {S x σ T : ℝ} (b : ℝ) (hS : 0 < S) (hx : 0 < x)
    (hσ : 0 < σ) (hT : 0 < T) :
    (x / S) ^ (2 * b / σ ^ 2) * gaussianPDFReal 0 1 (bsd2 x S b σ T) =
      Real.exp (b * T) * gaussianPDFReal 0 1 (bsd1 S x b σ T) := by
  have hsq : √T ^ 2 = T := Real.sq_sqrt hT.le
  have hs : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  rw [bsd2_eq hσ hT, bsd1, ← inv_div x S, Real.log_inv,
    Real.rpow_def_of_pos (div_pos hx hS), gaussianPDFReal, gaussianPDFReal, mul_left_comm,
    mul_left_comm (Real.exp (b * T)), ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one, sub_zero, mul_one, div_pow, mul_pow, hsq]
  field_simp
  ring

/-- The integral of the law of the running minimum over the levels up to `x`: the undiscounted put
struck at `x` and the carry term of the closed form. -/
private noncomputable def minLawIntegral (S b σ T x : ℝ) : ℝ :=
  Real.exp (b * T) * bsPutFormula x b σ S T + S * (σ ^ 2 / (2 * b)) *
    ((x / S) ^ (2 * b / σ ^ 2) * Phi (bsd2 x S b σ T) - Real.exp (b * T) * Phi (-bsd1 S x b σ T))

private theorem hasDerivAt_minLawIntegral {S b x σ T : ℝ} (hb : b ≠ 0) (hS : 0 < S) (hx : 0 < x)
    (hσ : 0 < σ) (hT : 0 < T) :
    HasDerivAt (minLawIntegral S b σ T)
      (Phi (-bsd2 S x b σ T) + (x / S) ^ (2 * b / σ ^ 2 - 1) * Phi (bsd2 x S b σ T)) x := by
  have hs : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have hput := (hasDerivAt_bsPutFormula_K (r := b) hS hσ hx hT).const_mul (Real.exp (b * T))
  have hpow := ((hasDerivAt_id x).div_const S).rpow_const (p := 2 * b / σ ^ 2)
    (.inl (div_pos hx hS).ne')
  have hcarry := (hpow.mul ((hasDerivAt_Phi _).comp x (hasDerivAt_bsd2_S (r := b) hS hσ hT hx))).sub
    (((hasDerivAt_Phi _).comp x (hasDerivAt_bsd1_K S b σ T hS hσ hT hx).neg).const_mul
      (Real.exp (b * T)))
  refine (hput.add (hcarry.const_mul (S * (σ ^ 2 / (2 * b))))).congr_deriv ?_
  have key := rpow_mul_gaussianPDFReal_bsd2 b hS hx hσ hT
  have he : Real.exp (b * T) * Real.exp (-(b * T)) = 1 := by rw [← Real.exp_add]; simp
  simp only [id_eq, Function.comp_apply, Pi.neg_apply, gaussianPDFReal_zero_one_neg]
  rw [← mul_assoc, he, one_mul, add_right_inj]
  have hbs : S * (σ ^ 2 / (2 * b)) * (1 / S * (2 * b / σ ^ 2)) = 1 := by field_simp
  linear_combination (x / S) ^ (2 * b / σ ^ 2 - 1) * Phi (bsd2 x S b σ T) * hbs +
    S * (σ ^ 2 / (2 * b)) * (1 / (x * σ * √T)) * key

private theorem tendsto_minLawIntegral {S σ T : ℝ} (b : ℝ) (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (minLawIntegral S b σ T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_bsd_S_atBot (r := -b) hS hσ hT
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hP1 := tendsto_Phi_atBot.comp h1
  have hP2 := tendsto_Phi_atBot.comp h2
  have hpow : Tendsto (fun x ↦ (x / S) ^ (2 * b / σ ^ 2) * Phi (bsd2 x S b σ T)) (𝓝[>] 0)
      (𝓝 0) := by
    have hu := (tendsto_gaussianPDFReal_zero_one_atBot.comp h2).const_mul (Real.exp (b * T))
    rw [mul_zero] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonneg (Real.rpow_nonneg (div_pos hx hS).le _) (Phi_nonneg _)
    · filter_upwards [self_mem_nhdsWithin,
        (tendsto_bsd_S_atBot (r := b) hS hσ hT).2.eventually_le_atBot (-1)] with x hx hle
      have hx : 0 < x := hx
      rw [Function.comp_apply, ← neg_bsd1_eq S x b hσ hT, gaussianPDFReal_zero_one_neg,
        ← rpow_mul_gaussianPDFReal_bsd2 b hS hx hσ hT]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_pos hx hS).le _)
      nlinarith [neg_mul_Phi_le_gaussianPDFReal (bsd2 x S b σ T), Phi_nonneg (bsd2 x S b σ T)]
  have h := (((hx.mul_const (Real.exp (-(b * T)))).mul hP1).sub (hP2.const_mul S)).const_mul
    (Real.exp (b * T)) |>.add ((hpow.sub (hP2.const_mul (Real.exp (b * T)))).const_mul
      (S * (σ ^ 2 / (2 * b))))
  simp only [Function.comp_def, zero_mul, mul_zero, sub_zero, add_zero] at h
  refine h.congr fun x ↦ ?_
  rw [minLawIntegral, bsPutFormula, neg_bsd1_eq S x b hσ hT, neg_bsd2_eq S x b hσ hT]

/-! ### The expected lowest price and the value -/

omit mΩ in
/-- If the sets on which a process reaches a level by time `T` are measurable, so is the lowest
price of a nonnegative process. -/
private theorem measurable_lowest {m₀ : MeasurableSpace Ω} (c : FloatingLookbackCall)
    {X : Unit → ℝ≥0 → Ω → ℝ} (hX : ∀ t ω, 0 ≤ X () t ω)
    (h : ∀ q : ℚ, MeasurableSet[m₀] {ω | ∃ t ≤ c.maturity, X () t ω ≤ q}) :
    Measurable[m₀] fun ω ↦ c.lowest (scenarioAt X ω) := by
  refine measurable_const.min (measurable_of_Iio fun x ↦ ?_)
  have hset : (fun ω ↦ ⨅ t : Set.Iic c.maturity, scenarioAt X ω () t) ⁻¹' Set.Iio x =
      ⋃ q : {q : ℚ // (q : ℝ) < x}, {ω | ∃ t ≤ c.maturity, X () t ω ≤ (q : ℚ)} := by
    ext ω
    have hb := FloatingLookbackCall.bddBelow_range (s := scenarioAt X ω) (hX · ω) c.maturity
    rw [Set.mem_preimage, Set.mem_Iio, ciInf_lt_iff hb]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Iic, scenarioAt,
      exists_prop]
    constructor
    · rintro ⟨t, ht, hlt⟩
      obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hlt
      exact ⟨q, hqx, t, ht, hq.le⟩
    · rintro ⟨q, hqx, t, ht, hq⟩
      exact ⟨t, ht, hq.trans_lt hqx⟩
  rw [hset]
  exact .iUnion fun q ↦ h q

private theorem integrable_lowest_gbm (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S : ℝ} (b σ : ℝ) (hS : 0 ≤ S) (c : FloatingLookbackCall) (hm : 0 ≤ c.runningMin) :
    Integrable (fun ω ↦ c.lowest (scenarioAt (pathAssets S b σ W) ω)) Q := by
  have hX := pathAssets_nonneg W hS b σ
  have hmeas : NullMeasurable (fun ω ↦ c.lowest (scenarioAt (pathAssets S b σ W) ω)) Q :=
    measurable_lowest (m₀ := NullMeasurableSpace.instMeasurableSpace (α := Ω) (μ := Q)) c hX
      fun q ↦ by
        have h := nullMeasurableSet_gbm_touched hB hW .down S q b σ c.maturity
        simp only [BarrierDirection.down_beyond] at h
        exact h
  refine Integrable.of_bound hmeas.aemeasurable.aestronglyMeasurable c.runningMin
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (c.lowest_nonneg hm (hX · ω))]
  exact c.lowest_le_runningMin _

/-- **The expected lowest price** of the Black–Scholes asset with carry `b ≠ 0`, when `σ, T > 0`
and the lowest price so far is `0 < m ≤ S`: `m` less the undiscounted put struck at `m` less the
carry term. -/
theorem integral_lowest_gbm (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S m b σ : ℝ} (hb : b ≠ 0) (hm : 0 < m) (hmS : m ≤ S) (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) :
    ∫ ω, (FloatingLookbackCall.mk T m).lowest (scenarioAt (pathAssets S b σ W) ω) ∂Q =
      m - Real.exp (b * T) * bsPutFormula m b σ S T - S * (σ ^ 2 / (2 * b)) *
        ((m / S) ^ (2 * b / σ ^ 2) * Phi (bsd2 m S b σ T) -
          Real.exp (b * T) * Phi (-bsd1 S m b σ T)) := by
  have hS : 0 < S := hm.trans_le hmS
  have hT' : (0 : ℝ) < T := hT
  set c := FloatingLookbackCall.mk T m
  set L : Ω → ℝ := fun ω ↦ c.lowest (scenarioAt (pathAssets S b σ W) ω)
  have hX := pathAssets_nonneg W hS.le b σ
  have hi : Integrable L Q := integrable_lowest_gbm hB hW b σ hS.le c hm.le
  have hmono : Monotone fun x ↦ Q.real {ω | L ω < x} := fun x y hxy ↦
    measureReal_mono fun ω (h : L ω < x) ↦ h.trans_le hxy
  have hlaw : ∀ x ∈ Set.Ioo 0 m, Q.real {ω | L ω < x} =
      Phi (-bsd2 S x b σ T) + (x / S) ^ (2 * b / σ ^ 2 - 1) * Phi (bsd2 x S b σ T) := by
    intro x hx
    rw [← measureReal_exists_gbmValue_lt hB hW b hx.1 (hx.2.trans_le hmS) hσ hT]
    congr 1
    ext ω
    exact c.lowest_lt_iff (s := scenarioAt (pathAssets S b σ W) ω) (hX · ω) hx.2.le
  have hcompl (x : ℝ) : Q.real {ω | x ≤ L ω} = 1 - Q.real {ω | L ω < x} := by
    have h := probReal_compl_eq_one_sub₀ (hi.aemeasurable.nullMeasurable measurableSet_Iio)
      (s := L ⁻¹' Set.Iio x)
    rwa [← Set.preimage_compl, Set.compl_Iio] at h
  rw [hi.integral_eq_integral_Ioc_meas_le (M := m)
      (.of_forall fun ω ↦ c.lowest_nonneg hm.le (hX · ω))
      (.of_forall fun _ ↦ c.lowest_le_runningMin _),
    ← intervalIntegral.integral_of_le hm.le]
  simp only [hcompl]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hmono.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hm
      (fun x hx ↦ (hasDerivAt_minLawIntegral hb hS hx.1 hσ hT').congr_deriv (hlaw x hx).symm)
      hmono.intervalIntegrable (tendsto_minLawIntegral b hS hσ hT')
      ((hasDerivAt_minLawIntegral hb hS hm hσ hT').continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, minLawIntegral]
  ring

/-- **The value of the floating-strike lookback call.** On the Black–Scholes asset with carry
`b ≠ 0`, discounted at the rate `r`, with the lowest price so far `0 < m ≤ S` and `σ, T > 0`, the
call is worth the closed form of Goldman, Sosin and Gatto with the dividend yield `r − b`. At
inception `m = S`. -/
theorem value_floatingLookbackCall (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S m b σ : ℝ} (r : ℝ) (hb : b ≠ 0) (hm : 0 < m) (hmS : m ≤ S) (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (FloatingLookbackCall.mk T m) =
      lookbackFloatingFormula 1 S m r (r - b) σ T := by
  have hS : 0 < S := hm.trans_le hmS
  have hT' : (0 : ℝ) < T := hT
  have hmean : ∫ ω, pathAssets S b σ W () T ω ∂Q = S * Real.exp (b * T) := by
    simpa [pathAssets_eq_gbmValue] using integral_rpow_gbmValue hB.toIsPreBrownianReal hS b σ 1 T
  have hint : Integrable (pathAssets S b σ W () T) Q := by
    simpa [pathAssets_eq_gbmValue] using!
      integrable_rpow_gbmValue hB.toIsPreBrownianReal hS b σ 1 T
  have hpow : (S / m) ^ (-(2 * b / σ ^ 2)) = (m / S) ^ (2 * b / σ ^ 2) := by
    rw [Real.rpow_neg (div_pos hS hm).le, ← Real.inv_rpow (div_pos hS hm).le, inv_div]
  have hd : -bsd1 S m b σ T + 2 * b * √T / σ = bsd2 m S b σ T := by
    have hs : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT').ne'
    rw [neg_bsd1_eq S m b hσ hT', bsd2_eq hσ hT', bsd2_eq hσ hT']
    field_simp
    rw [Real.sq_sqrt hT'.le]
    ring
  simp only [HasCashflows.value, HasCashflows.valueOf, FloatingLookbackCall.pathPV_eq]
  rw [integral_const_mul]
  have hsub := integral_sub hint (integrable_lowest_gbm hB hW b σ hS.le ⟨T, m⟩ hm.le)
  rw [hmean, integral_lowest_gbm hB hW hb hm hmS hσ hT] at hsub
  refine (congrArg _ hsub).trans ?_
  have he : Real.exp (b * T) * Real.exp (-(b * T)) = 1 := by rw [← Real.exp_add]; simp
  have hq : Real.exp (-(r - b) * T) = Real.exp (-r * T) * Real.exp (b * T) := by
    rw [← exp_carry_sub_rate_mul]
    ring_nf
  simp only [lookbackFloatingFormula, sub_sub_cancel, one_mul, neg_one_mul, hpow, hd, hq,
    bsPutFormula, Phi_neg]
  linear_combination (-Real.exp (-r * T) * m * (1 - Phi (bsd2 S m b σ T))) * (-he)

/-! ### Prices in the Black–Scholes market -/

section Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {S r σ : ℝ}

/-- **The market price of the floating-strike lookback call with dividends.** In the Black–Scholes
market with physical drift `a` and rate `r`, on an asset with the dividend yield `q ≠ r`, every
pricing measure up to a horizon `U ≥ T` gives the call the price `lookbackFloatingFormula`. All
paths of `W` are continuous, `σ, T > 0`, and the lowest price so far is `0 < m ≤ S`. -/
theorem price_exDividend_floatingLookbackCall_of_isPricingMeasure
    (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {a q m : ℝ}
    {T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hW.measurable S a r σ).IsPricingMeasure U R)
    (hq : q ≠ r) (hm : 0 < m) (hmS : m ≤ S) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW.measurable S a r σ).price R (ExDividendClaim.mk q (FloatingLookbackCall.mk T m)) =
      lookbackFloatingFormula 1 S m r q σ T := by
  have hS : 0 < S := hm.trans_le hmS
  have := constGirsanovMeasure_isProbabilityMeasure hW ((a - r) / σ) U
  have hX (t : ℝ≥0) : Measurable[natFiltration hW.measurable t] (pathAssets S (a - q) σ W () t) :=
    ((market μ hW.measurable S (a - q) r σ).asset_adapted () t).measurable
  have hl : Measurable[natFiltration hW.measurable U] fun ω ↦
      (FloatingLookbackCall.mk T m).lowest (scenarioAt (pathAssets S (a - q) σ W) ω) := by
    refine measurable_lowest _ (pathAssets_nonneg W hS.le (a - q) σ) fun x ↦ ?_
    have h := measurableSet_forall_mem_of_isOpen hX
      (fun ω ↦ by have := hWcont ω; simp only [pathAssets]; fun_prop) (isOpen_Ioi (a := (x : ℝ))) T
    refine (natFiltration hW.measurable).mono hU _ ?_
    convert h.compl using 1
    ext ω
    simp
  have hsm : StronglyMeasurable[natFiltration hW.measurable U] fun ω ↦
      HasCashflows.pathPV (fun t : ℝ≥0 ↦ Real.exp (-r * t))
        (scenarioAt (pathAssets S (a - q) σ W) ω) (FloatingLookbackCall.mk T m) := by
    simp only [FloatingLookbackCall.pathPV_eq]
    exact ((((hX T).mono ((natFiltration hW.measurable).mono hU) le_rfl).sub hl).const_mul
      _).stronglyMeasurable
  rw [price_exDividendClaim]
  refine (hsm.integral_eq_of_trim_eq
    (trim_eq_of_isPricingMeasure hW hWcont hS.ne' hσ.ne' le_rfl hR)).trans ?_
  have hv := value_floatingLookbackCall
    (isBrownianReal_girsanovDriver ⟨hW.toIsPreBrownianReal, .of_forall hWcont⟩ hW.measurable
    ((a - r) / σ) U)
    (measurable_girsanovDriver hW.measurable _ U) r (sub_ne_zero.2 hq.symm) hm hmS hσ hT
  rw [sub_sub_cancel] at hv
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans hv
  have hp : ∀ t ≤ T, pathAssets S (a - q) σ W () t ω =
      pathAssets S (r - q) σ (girsanovDriver W ((a - r) / σ) U) () t ω := fun t ht ↦ by
    have h := pathAssets_eq_girsanovDriver (W := W) (S_0 := S) (m := a - q) (r := r - q) hσ.ne'
      (ht.trans hU) ω
    rwa [sub_sub_sub_cancel_right] at h
  simp only [FloatingLookbackCall.pathPV_eq, FloatingLookbackCall.lowest, scenarioAt]
  rw [hp T le_rfl, iInf_congr fun t : Set.Iic T ↦ hp t t.2]

/-- **The market price of the floating-strike lookback call.** In the Black–Scholes market with
rate `r ≠ 0`, every pricing measure up to a horizon `U ≥ T` gives the call the price
`lookbackFloatingFormula`, without dividends. The physical drift `a` does not enter. All paths of
`W` are continuous, `σ, T > 0`, and the lowest price so far is `0 < m ≤ S`, with `m = S` at
inception. -/
theorem price_floatingLookbackCall_of_isPricingMeasure (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {a m : ℝ}
    {T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hW.measurable S a r σ).IsPricingMeasure U R)
    (hr : r ≠ 0) (hm : 0 < m) (hmS : m ≤ S) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW.measurable S a r σ).price R (FloatingLookbackCall.mk T m) =
      lookbackFloatingFormula 1 S m r 0 σ T := by
  rw [← price_exDividendClaim_zero, price_exDividend_floatingLookbackCall_of_isPricingMeasure hW
    hWcont hR hr.symm hm hmS hσ hT hU]

end Market

end MathFinLib.Contracts.BlackScholes
