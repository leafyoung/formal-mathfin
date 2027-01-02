/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ProportionalCosts
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.Filtration

/-!
# Integrable claims under transaction costs do not split into integrable trades

In Schachermayer's model the price of the assets in terms of each other is a bid-ask matrix, a
position is solvent when trading can bring it to a nonnegative one, and the claims attainable from
zero are `A = ∑ₜ L⁰(−Kₜ; 𝓕ₜ)`. Jacka, Berkaoui and Warren rewrite `A` as `∑ₜ Cₜ`, where `Cₜ`
holds the trades known at time `t`: the `𝓕ₜ`-measurable `X` with `c X ∈ A` for every bounded
`𝓕ₜ`-measurable `c ≥ 0`. For a weight `φ : Ω → (0, 1]` they conjecture, in Problem 4.17, that the
integrable claims split into integrable trades: `A ∩ L¹_φ = ∑ₜ (Cₜ ∩ L¹_φ)`, with `A` closed and
arbitrage-free.

The equality fails for the weight `φ = 1` (`exists_bounded_claim_no_integrable_decomposition`).
There are two assets, the first one cash, and two dates. The price `S₀ = 2^(N+1)` of the second
asset has infinite mean, and `S₁ = S₀ ± 1` with a fair sign known at date `1`. The claim which pays
the sign in cash is bounded and attainable. In every decomposition of it into trades known at the
two dates the first trade is not integrable: its cash position has to be `−S₀`, the price of one
unit of the asset.

The prices are unbounded and the field at the first date is not trivial (the source does not ask
for that). The weight `φ = 1` is used; weights chosen to fit the claim and the prices, such as
`1 / S₀`, are not excluded by this example. The second half of the problem, whether `A ∩ L¹_φ` is
the closure in `L¹_φ` of `∑ₜ (Cₜ ∩ L¹_φ)`, is not treated.

## Main definitions

* `IsBidAskMatrix`: positive entries, unit diagonal, no gain from an intermediate asset.
* `solvencyCone`: the cone spanned by the unit vectors and the vectors `πⁱʲ eᵢ − eⱼ`.
* `bidAskTrades`: the trades `L⁰(−Kₜ; 𝓕ₜ)` of one date.
* `bidAskClaims`: the claims `A` attainable from zero.
* `bidAskKnownTrades`: the trades `Cₜ` known at time `t`.
* `twoAssetBidAsk`: the matrix of cash and one asset.

## Main results

* `ProportionalCostMarket.mem_solvencyCone_iff`: in a market with proportional costs the solvent
  positions are those of nonnegative liquidation value.
* `exists_bounded_claim_no_integrable_decomposition`: a closed arbitrage-free market and a bounded
  attainable claim whose first trade is never integrable.

## References

* [Jacka, Berkaoui and Warren, *No arbitrage and closure results for trading cones with transaction
  costs*][JackaBerkaouiWarren2008], Problem 4.17
* [Schachermayer, *The fundamental theorem of asset pricing under proportional transaction costs in
  finite discrete time*][Schachermayer2004]

## Tags

transaction costs, bid-ask spread, solvency cone, attainable claims, integrability, superhedging,
MSC 91G10, MSC 60G42, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section General

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] [DecidableEq κ]

/-- A **bid-ask matrix**: `πⁱʲ` units of asset `i` buy one unit of asset `j`. -/
structure IsBidAskMatrix (π : κ → κ → ℝ) : Prop where
  pos : ∀ i j, 0 < π i j
  diag : ∀ i, π i i = 1
  le_mul : ∀ i j k, π i k ≤ π i j * π j k

/-- The **solvency cone** of a bid-ask matrix: the positions which can be traded into a
nonnegative one. -/
def solvencyCone (π : κ → κ → ℝ) : PointedCone ℝ (κ → ℝ) :=
  PointedCone.hull ℝ (Set.range (fun i ↦ Pi.single i 1) ∪
    Set.range fun p : κ × κ ↦ π p.1 p.2 • Pi.single p.1 1 - Pi.single p.2 1)

variable (P : Measure Ω) (𝓕 : Filtration ι mΩ) (π : ι → Ω → κ → κ → ℝ)

/-- The **trades of date `t`**, `L⁰(−Kₜ; 𝓕ₜ)`: the portfolios available at price zero. -/
def bidAskTrades (t : ι) : Set (Ω → κ → ℝ) :=
  {X | Measurable[𝓕 t] X ∧ ∀ᵐ ω ∂P, -X ω ∈ solvencyCone (π t ω)}

variable [Fintype ι]

/-- The **claims attainable from zero**, `A = ∑ₜ L⁰(−Kₜ; 𝓕ₜ)`. -/
def bidAskClaims : Set (Ω → κ → ℝ) :=
  {X | ∃ ξ : ι → Ω → κ → ℝ, (∀ t, ξ t ∈ bidAskTrades P 𝓕 π t) ∧ X =ᵐ[P] ∑ t, ξ t}

/-- The **trades known at time `t`**, `Cₜ`: the `𝓕ₜ`-measurable `X` of which every bounded
nonnegative `𝓕ₜ`-measurable multiple is attainable. -/
def bidAskKnownTrades (t : ι) : Set (Ω → κ → ℝ) :=
  {X | Measurable[𝓕 t] X ∧ ∀ c : Ω → ℝ, Measurable[𝓕 t] c → (∀ ω, 0 ≤ c ω) →
    (∃ B, ∀ ω, c ω ≤ B) → c • X ∈ bidAskClaims P 𝓕 π}

end General

/-! ### Cash and one asset -/

/-- The bid-ask matrix of cash and one asset, bought at `ask` and sold at `bid`. -/
noncomputable def twoAssetBidAsk (bid ask : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, ask], ![bid⁻¹, 1]]

section TwoAssets

variable {bid ask : ℝ}

lemma isBidAskMatrix_twoAssetBidAsk (hb : 0 < bid) (h : bid ≤ ask) :
    IsBidAskMatrix (twoAssetBidAsk bid ask) := by
  have ha := hb.trans_le h
  have h1 : 1 ≤ ask * bid⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hb]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j k ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoAssetBidAsk, ha, hb]
  · fin_cases i <;> simp [twoAssetBidAsk]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [twoAssetBidAsk, h1, mul_comm bid⁻¹ ask]

/-- **A position in cash and one asset is solvent exactly when its liquidation value is
nonnegative**: a long position is sold at the bid, a short one bought back at the ask. -/
theorem mem_solvencyCone_twoAssetBidAsk_iff (hb : 0 < bid) (h : bid ≤ ask) (x : Fin 2 → ℝ) :
    x ∈ solvencyCone (twoAssetBidAsk bid ask) ↔
      0 ≤ x 0 + max (x 1) 0 * bid - max (-x 1) 0 * ask := by
  constructor
  · intro hx
    have key {p : ℝ} (hp : p ∈ Set.Icc bid ask) : 0 ≤ x 0 + p * x 1 := by
      refine Submodule.span_induction (p := fun y _ ↦ 0 ≤ y 0 + p * y 1) ?_ (by simp)
        (fun y z _ _ hy hz ↦ ?_) (fun r y _ hy ↦ ?_) hx
      · have h1 : 1 ≤ p * bid⁻¹ := by rw [← div_eq_mul_inv, one_le_div hb]; exact hp.1
        rintro y (⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
        · fin_cases i <;> simp [hb.le.trans hp.1]
        · fin_cases i <;> fin_cases j <;> simp [twoAssetBidAsk, hp.2, h1]
      · simp only [Pi.add_apply]
        linarith
      · have h := mul_nonneg r.2 hy
        change 0 ≤ r.1 * y 0 + p * (r.1 * y 1)
        linarith
    rcases le_total (x 1) 0 with h1 | h1
    · simpa [h1, mul_comm] using key ⟨h, le_rfl⟩
    · simpa [h1, mul_comm] using key ⟨le_rfl, h⟩
  · intro hx
    have he : (Pi.single 0 1 : Fin 2 → ℝ) ∈ solvencyCone (twoAssetBidAsk bid ask) :=
      PointedCone.subset_hull (.inl ⟨0, rfl⟩)
    have hg (i j : Fin 2) : twoAssetBidAsk bid ask i j • Pi.single i 1 - Pi.single j 1 ∈
        solvencyCone (twoAssetBidAsk bid ask) :=
      PointedCone.subset_hull (.inr ⟨(i, j), rfl⟩)
    rcases le_total (x 1) 0 with h1 | h1
    · have hx' : x = (x 0 + ask * x 1) • Pi.single 0 1 +
          (-x 1) • (twoAssetBidAsk bid ask 0 1 • Pi.single 0 1 - Pi.single 1 1) := by
        ext i
        fin_cases i <;> simp [twoAssetBidAsk, mul_comm]
      rw [hx']
      exact add_mem (PointedCone.smul_mem _ (by simpa [h1, mul_comm] using hx) he)
        (PointedCone.smul_mem _ (neg_nonneg.2 h1) (hg 0 1))
    · have hx' : x = (x 0 + bid * x 1) • Pi.single 0 1 +
          (bid * x 1) • (twoAssetBidAsk bid ask 1 0 • Pi.single 1 1 - Pi.single 0 1) := by
        ext i
        fin_cases i
        · simp [twoAssetBidAsk]
        · simp [twoAssetBidAsk]
          field_simp
      rw [hx']
      exact add_mem (PointedCone.smul_mem _ (by simpa [h1, mul_comm] using hx) he)
        (PointedCone.smul_mem _ (mul_nonneg hb.le h1) (hg 1 0))

/-- **In a market with proportional costs the solvency cone is where the liquidation value is
nonnegative**, which is the condition on an admissible strategy. -/
theorem ProportionalCostMarket.mem_solvencyCone_iff {Ω : Type*} [MeasurableSpace Ω]
    (M : ProportionalCostMarket Ω) (φ₀ φ₁ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ![φ₀ t ω, φ₁ t ω] ∈ solvencyCone (twoAssetBidAsk (M.bid t ω) (M.ask t ω)) ↔
      0 ≤ M.liquidation φ₀ φ₁ t ω :=
  mem_solvencyCone_twoAssetBidAsk_iff (M.bid_pos t ω) (M.bid_lt_ask t ω).le _

end TwoAssets

/-! ### The market of the counterexample -/

namespace BidAskExample

/-- The atom `(n, e)` has probability `2^-(n+2)`. -/
private noncomputable def law : Measure (ℕ × Bool) :=
  Measure.sum fun ω ↦ (2⁻¹ : ℝ≥0∞) ^ (ω.1 + 2) • Measure.dirac ω

private instance : IsProbabilityMeasure law := by
  constructor
  have h2 (n : ℕ) : ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) ^ (n + 2) = 2⁻¹ ^ (n + 1) := by
    rw [tsum_bool, ← two_mul, pow_succ' (2⁻¹ : ℝ≥0∞) (n + 1), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  simp only [law, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [tsum_prod', tsum_congr h2, ENNReal.tsum_geometric_add_one,
    ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma law_singleton_ne_zero (ω : ℕ × Bool) : law {ω} ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_ (Measure.le_sum _ ω _))
  simp [ENNReal.pow_pos]

private lemma ae_law {p : ℕ × Bool → Prop} : (∀ᵐ ω ∂law, p ω) ↔ ∀ ω, p ω := by
  rw [ae_iff_of_countable]
  exact forall_congr' fun ω ↦ imp_iff_right (law_singleton_ne_zero ω)

private def field : Filtration (Fin 2) (inferInstance : MeasurableSpace (ℕ × Bool)) where
  seq t := if t = 0 then MeasurableSpace.comap Prod.fst ⊤ else inferInstance
  mono' s t hst := by
    dsimp only
    split_ifs with hs ht ht
    · exact le_rfl
    · exact measurable_fst.comap_le.trans' (MeasurableSpace.comap_mono le_top)
    · exact absurd (le_antisymm (ht ▸ hst) (Fin.zero_le s)) hs
    · exact le_rfl
  le' t := by
    split_ifs
    · exact fun s _ ↦ MeasurableSet.of_discrete
    · exact le_rfl

private def sign (ω : ℕ × Bool) : ℝ := if ω.2 then 1 else -1

private def price (t : Fin 2) (ω : ℕ × Bool) : ℝ :=
  if t = 0 then 2 ^ (ω.1 + 1) else 2 ^ (ω.1 + 1) + sign ω

private noncomputable def bidAsk (t : Fin 2) (ω : ℕ × Bool) : Fin 2 → Fin 2 → ℝ :=
  twoAssetBidAsk (price t ω) (price t ω)

private lemma price_pos (t : Fin 2) (ω : ℕ × Bool) : 0 < price t ω := by
  have h : (2 : ℝ) ≤ 2 ^ (ω.1 + 1) := le_self_pow₀ one_le_two (Nat.succ_ne_zero _)
  unfold price sign
  split_ifs <;> linarith

private lemma isBidAskMatrix_bidAsk (t : Fin 2) (ω : ℕ × Bool) : IsBidAskMatrix (bidAsk t ω) :=
  isBidAskMatrix_twoAssetBidAsk (price_pos t ω) le_rfl

/-- With one price for buying and selling the solvent positions are those of nonnegative value. -/
private lemma mem_solvencyCone_iff (t : Fin 2) (ω : ℕ × Bool) (x : Fin 2 → ℝ) :
    x ∈ solvencyCone (bidAsk t ω) ↔ 0 ≤ x 0 + price t ω * x 1 := by
  have h : max (x 1) 0 - max (-x 1) 0 = x 1 := by
    rcases le_total (x 1) 0 with h | h <;> simp [h]
  rw [bidAsk, mem_solvencyCone_twoAssetBidAsk_iff (price_pos t ω) le_rfl, add_sub_assoc, ← sub_mul,
    h, mul_comm]

private lemma mem_trades_iff (t : Fin 2) (X : ℕ × Bool → Fin 2 → ℝ) :
    X ∈ bidAskTrades law field bidAsk t ↔
      Measurable[field t] X ∧ ∀ ω, X ω 0 + price t ω * X ω 1 ≤ 0 := by
  refine and_congr_right fun _ ↦ ae_law.trans (forall_congr' fun ω ↦ ?_)
  rw [mem_solvencyCone_iff]
  simp only [Pi.neg_apply, mul_neg, ← neg_add, neg_nonneg]

/-- A variable known at the first date does not depend on the sign. -/
private lemma eq_of_measurable_zero {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℕ × Bool → β} (hf : Measurable[field 0] f) (n : ℕ) (b b' : Bool) :
    f (n, b) = f (n, b') := by
  obtain ⟨s, -, hs⟩ := hf (measurableSet_singleton (f (n, b)))
  have h : (n, b) ∈ Prod.fst ⁻¹' s := hs ▸ rfl
  have h' : (n, b') ∈ f ⁻¹' {f (n, b)} := hs ▸ h
  exact (Set.mem_singleton_iff.1 h').symm

/-- The value of the claim `X` at the price of the last date. -/
private def value (X : ℕ × Bool → Fin 2 → ℝ) (ω : ℕ × Bool) : ℝ := X ω 0 + price 1 ω * X ω 1

/-- A claim is attainable exactly when its values at the two signs have a nonpositive sum. -/
private lemma mem_claims_iff (X : ℕ × Bool → Fin 2 → ℝ) :
    X ∈ bidAskClaims law field bidAsk ↔ ∀ n, value X (n, true) + value X (n, false) ≤ 0 := by
  constructor
  · rintro ⟨ξ, hξ, hX⟩ n
    have h0 := (mem_trades_iff 0 _).1 (hξ 0)
    have h1 := ((mem_trades_iff 1 _).1 (hξ 1)).2
    have hX' (ω) : X ω = ξ 0 ω + ξ 1 ω := by
      rw [ae_law.1 hX ω, Fin.sum_univ_two, Pi.add_apply]
    have hc := eq_of_measurable_zero h0.1 n false true
    have h2 := h0.2 (n, true)
    have h3 := h1 (n, true)
    have h4 := h1 (n, false)
    simp only [value, hX', hc, Pi.add_apply, price, sign, one_ne_zero, ite_true, ite_false,
      Bool.false_eq_true] at h2 h3 h4 ⊢
    linarith
  · intro h
    set a : ℕ × Bool → Fin 2 → ℝ := fun ω ↦
      ![-(value X (ω.1, true) * price 0 (ω.1, true)), value X (ω.1, true)] with ha
    have ham : Measurable[field 0] a :=
      (measurable_from_top (f := fun n ↦
          ![-(value X (n, true) * price 0 (n, true)), value X (n, true)])).comp
        (comap_measurable Prod.fst)
    have h0 : a ∈ bidAskTrades law field bidAsk 0 := by
      refine (mem_trades_iff 0 _).2 ⟨ham, fun ω ↦ le_of_eq ?_⟩
      simp only [ha, price, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h1 : X - a ∈ bidAskTrades law field bidAsk 1 := by
      refine (mem_trades_iff 1 _).2
        ⟨(measurable_of_countable _ : Measurable (X - a)), fun ⟨n, b⟩ ↦ ?_⟩
      have key : (X - a) (n, b) 0 + price 1 (n, b) * (X - a) (n, b) 1 =
          value X (n, b) - value X (n, true) * sign (n, b) := by
        simp only [value, ha, price, one_ne_zero, ite_true, ite_false, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [key]
      cases b
      · have := h n
        simp only [sign, Bool.false_eq_true, ite_false]
        linarith
      · simp [sign]
    refine ⟨![a, X - a], fun t ↦ ?_, ae_of_all _ fun ω ↦ by simp [Fin.sum_univ_two]⟩
    fin_cases t
    exacts [h0, h1]

private lemma isClosed_claims (Xs : ℕ → ℕ × Bool → Fin 2 → ℝ) (X : ℕ × Bool → Fin 2 → ℝ)
    (h : ∀ k, Xs k ∈ bidAskClaims law field bidAsk) (hX : TendstoInMeasure law Xs atTop X) :
    X ∈ bidAskClaims law field bidAsk := by
  obtain ⟨k, -, hk⟩ := hX.exists_seq_tendsto_ae
  rw [ae_law] at hk
  refine (mem_claims_iff X).2 fun n ↦ ?_
  have hv (ω) : Tendsto (fun i ↦ value (Xs (k i)) ω) atTop (𝓝 (value X ω)) :=
    (tendsto_pi_nhds.1 (hk ω) 0).add ((tendsto_pi_nhds.1 (hk ω) 1).const_mul _)
  exact le_of_tendsto' ((hv (n, true)).add (hv (n, false))) fun i ↦
    (mem_claims_iff _).1 (h (k i)) n

private lemma noArbitrage (X : ℕ × Bool → Fin 2 → ℝ) (hX : X ∈ bidAskClaims law field bidAsk)
    (h0 : ∀ᵐ ω ∂law, 0 ≤ X ω) : X =ᵐ[law] 0 := by
  rw [ae_law] at h0
  refine ae_law.2 fun ⟨n, b⟩ ↦ ?_
  have hv (ω) : 0 ≤ value X ω :=
    add_nonneg (h0 ω 0) (mul_nonneg (price_pos 1 ω).le (h0 ω 1))
  have hz : value X (n, b) = 0 := by
    have := (mem_claims_iff X).1 hX n
    have := hv (n, true)
    have := hv (n, false)
    cases b <;> linarith
  have h1 : 0 ≤ X (n, b) 0 := h0 _ 0
  have h2 : 0 ≤ price 1 (n, b) * X (n, b) 1 := mul_nonneg (price_pos 1 _).le (h0 _ 1)
  unfold value at hz
  have h3 : price 1 (n, b) * X (n, b) 1 = 0 := by linarith
  ext i
  fin_cases i
  · change X (n, b) 0 = 0
    linarith
  · exact (mul_eq_zero.1 h3).resolve_left (price_pos 1 _).ne'

/-- The claim which pays the sign in cash. -/
private def claim (ω : ℕ × Bool) : Fin 2 → ℝ := ![sign ω, 0]

private lemma claim_mem : claim ∈ bidAskClaims law field bidAsk :=
  (mem_claims_iff _).2 fun n ↦ by simp [value, claim, sign]

/-- In every decomposition of the claim the first trade buys one unit of the asset. -/
private lemma first_trade (ξ : Fin 2 → ℕ × Bool → Fin 2 → ℝ)
    (hξ : ∀ t, ξ t ∈ bidAskKnownTrades law field bidAsk t) (h : claim =ᵐ[law] ∑ t, ξ t) (n : ℕ) :
    ξ 0 (n, true) 0 = -2 ^ (n + 1) := by
  rw [Filter.EventuallyEq, ae_law] at h
  set a := ξ 0 with ha
  set b := ξ 1 with hb
  have hsum (ω) : claim ω = a ω + b ω := by
    rw [h ω, Fin.sum_univ_two, Pi.add_apply]
  -- the trade known at the first date is solvent on each atom of that date
  set c : ℕ × Bool → ℝ := fun ω ↦ if ω.1 = n then 1 else 0 with hc
  have hA := (mem_claims_iff _).1 <| (hξ 0).2 c
    ((measurable_from_top (f := fun m : ℕ ↦ if m = n then (1 : ℝ) else 0)).comp
      (comap_measurable Prod.fst))
    (fun ω ↦ by simp only [hc]; split_ifs <;> norm_num)
    ⟨1, fun ω ↦ by simp only [hc]; split_ifs <;> norm_num⟩
  have haf : a (n, false) = a (n, true) := eq_of_measurable_zero (hξ 0).1 n false true
  have h0 := hA n
  simp only [← ha, value, hc, ite_true, one_smul, Pi.smul_apply', haf, price, sign, one_ne_zero,
    ite_false, Bool.false_eq_true] at h0
  -- the trade known at the second date is solvent on each atom of that date
  have hB (e : Bool) : value b (n, e) ≤ 0 := by
    set d : ℕ × Bool → ℝ := fun ω ↦ if ω = (n, e) then 1 else 0 with hd
    have h1 := (mem_claims_iff _).1 ((hξ 1).2 d (measurable_of_countable _ : Measurable d)
      (fun ω ↦ by simp only [hd]; split_ifs <;> norm_num)
      ⟨1, fun ω ↦ by simp only [hd]; split_ifs <;> norm_num⟩) n
    cases e <;> simpa [← hb, value, hd] using h1
  have hbv (e : Bool) :
      value b (n, e) = sign (n, e) - (a (n, e) 0 + price 1 (n, e) * a (n, e) 1) := by
    have h0' : b (n, e) 0 = sign (n, e) - a (n, e) 0 := by
      have := congrFun (hsum (n, e)) 0
      simp only [claim, Matrix.cons_val_zero, Pi.add_apply] at this
      linarith
    have h1' : b (n, e) 1 = -a (n, e) 1 := by
      have := congrFun (hsum (n, e)) 1
      simp only [claim, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply] at this
      linarith
    rw [value, h0', h1']
    ring
  have ht := (hbv true).symm.trans_le (hB true)
  have hf := (hbv false).symm.trans_le (hB false)
  simp only [haf, price, sign, one_ne_zero, ite_true, ite_false, Bool.false_eq_true] at ht hf
  have h1 : a (n, true) 1 = 1 := by linarith
  rw [h1] at h0 ht hf
  linarith

private lemma not_integrable_first_trade (ξ : Fin 2 → ℕ × Bool → Fin 2 → ℝ)
    (hξ : ∀ t, ξ t ∈ bidAskKnownTrades law field bidAsk t) (h : claim =ᵐ[law] ∑ t, ξ t) :
    ¬Integrable (ξ 0) law := by
  intro hint
  rw [law, integrable_sum_dirac_iff fun ω ↦ ENNReal.pow_ne_top (by simp)] at hint
  have h0 := (hint.comp_injective (i := fun n : ℕ ↦ (n, true))
    fun _ _ h ↦ (Prod.ext_iff.1 h).1).tendsto_atTop_zero
  suffices h3 : ∀ n : ℕ, (1 / 2 : ℝ) ≤ (2⁻¹ : ℝ≥0∞).toReal ^ (n + 2) * ‖ξ 0 (n, true)‖ by
    have := ge_of_tendsto' h0 fun n ↦ (h3 n).trans_eq (by simp [ENNReal.toReal_pow])
    norm_num at this
  intro n
  have h1 : (2 : ℝ) ^ (n + 1) ≤ ‖ξ 0 (n, true)‖ := by
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ 0)
    rw [first_trade ξ hξ h, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h2 : (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞).toReal ^ (n + 2) * 2 ^ (n + 1) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_succ (2⁻¹ : ℝ) (n + 1), mul_right_comm,
      ← mul_pow]
    norm_num
  rw [h2]
  gcongr

end BidAskExample

open BidAskExample in
/-- **The integrable decomposition of the claim cone fails for the weight `1`.** There is a market
with two assets and two dates whose cone of attainable claims is closed in probability and
arbitrage-free, and a bounded attainable claim `X` such that in every decomposition `X = ξ₀ + ξ₁`
into trades known at the two dates, `ξ₀` is not integrable. So `X` lies in `A ∩ L¹` and not in
`(C₀ ∩ L¹) + (C₁ ∩ L¹)`. -/
theorem exists_bounded_claim_no_integrable_decomposition :
    ∃ (P : Measure (ℕ × Bool)) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration (Fin 2) (inferInstance : MeasurableSpace (ℕ × Bool)))
      (π : Fin 2 → ℕ × Bool → Fin 2 → Fin 2 → ℝ),
      (∀ t ω, IsBidAskMatrix (π t ω)) ∧ (∀ t i j, Measurable[𝓕 t] fun ω ↦ π t ω i j) ∧
      (∀ (Xs : ℕ → ℕ × Bool → Fin 2 → ℝ) X, (∀ k, Xs k ∈ bidAskClaims P 𝓕 π) →
        TendstoInMeasure P Xs atTop X → X ∈ bidAskClaims P 𝓕 π) ∧
      (∀ X ∈ bidAskClaims P 𝓕 π, (∀ᵐ ω ∂P, 0 ≤ X ω) → X =ᵐ[P] 0) ∧
      ∃ X ∈ bidAskClaims P 𝓕 π, (∀ ω, ‖X ω‖ ≤ 1) ∧
        ∀ ξ : Fin 2 → ℕ × Bool → Fin 2 → ℝ, (∀ t, ξ t ∈ bidAskKnownTrades P 𝓕 π t) →
          X =ᵐ[P] ∑ t, ξ t → ¬Integrable (ξ 0) P := by
  refine ⟨law, inferInstance, field, bidAsk, isBidAskMatrix_bidAsk, fun t i j ↦ ?_,
    isClosed_claims, noArbitrage, claim, claim_mem, fun ω ↦ ?_, not_integrable_first_trade⟩
  · fin_cases t
    · exact (measurable_from_top (f := fun n : ℕ ↦ bidAsk 0 (n, true) i j)).comp
        (comap_measurable Prod.fst)
    · exact (measurable_of_countable _ : Measurable fun ω ↦ bidAsk 1 ω i j)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    fin_cases i
    · cases h : ω.2 <;> simp [claim, sign, h]
    · simp [claim]

end MathFinLib

