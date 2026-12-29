/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.Aave

/-!
# Partial repayment and collateral seizure

All balances are expressed in one numéraire at a fixed oracle price. A liquidator repays debt and
receives collateral worth a positive multiple of the repayment. Available collateral, the amount
offered, and the protocol's close factor limit execution after eligibility has been determined.
The multiplier includes the bonus.

## Main definitions

* `liquidationRepayment`: the largest repayment meeting the three execution constraints.

## Main results

* `le_liquidationRepayment_iff` and `liquidationRepayment_bounds`: feasible sizes and balances.
* `healthFactor_increases_iff`: for a partial close, the bonus sets the threshold for improvement.
* `restores_health_iff`: the repayment needed to restore a surviving debt to a health factor of one.

## References

* [Aave, *Aave Protocol V2*][Aave2020], liquidation and health factor

## Tags

lending, collateral, close factor, liquidation bonus, MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib.DeFi.Aave

/-- The accepted repayment at a fixed price, with close factor `f` and seizure multiple `g`. -/
noncomputable def liquidationRepayment (offered C D f g : ℝ) : ℝ :=
  min offered (min (f * D) (C / g))

theorem le_liquidationRepayment_iff {r offered C D f g : ℝ} (hg : 0 < g) :
    r ≤ liquidationRepayment offered C D f g ↔ r ≤ offered ∧ r ≤ f * D ∧ g * r ≤ C := by
  simp [liquidationRepayment, le_min_iff, le_div_iff₀ hg, mul_comm r g]

/-- At the accepted size the position has nonnegative remaining collateral and debt. -/
theorem liquidationRepayment_bounds {offered C D f g : ℝ}
    (ho : 0 ≤ offered) (hC : 0 ≤ C) (hD : 0 ≤ D) (hf : f ∈ Set.Icc 0 1) (hg : 0 < g) :
    let r := liquidationRepayment offered C D f g
    0 ≤ r ∧ r ≤ offered ∧ 0 ≤ C - g * r ∧ 0 ≤ D - r := by
  dsimp only
  obtain ⟨hr, hcap, hcoll⟩ := (le_liquidationRepayment_iff hg).mp
    (le_refl (liquidationRepayment offered C D f g))
  exact ⟨le_min ho (le_min (mul_nonneg hf.1 hD) (div_nonneg hC hg.le)),
    hr, sub_nonneg.mpr hcoll, sub_nonneg.mpr (hcap.trans (mul_le_of_le_one_left hD hf.2))⟩

/-- With positive repayment and residual debt, the health factor strictly increases exactly when
the initial collateral exceeds the seizure multiple times total debt. Fees are included in `D`. -/
theorem healthFactor_increases_iff {C D θ g r : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hD : r < D) :
    healthFactorV1 C θ D 0 < healthFactorV1 (C - g * r) θ (D - r) 0 ↔ g * D < C := by
  simp only [healthFactorV1, add_zero, div_lt_div_iff₀ (hr.trans hD) (sub_pos.mpr hD)]
  have h : (C - g * r) * θ * D - C * θ * (D - r) = (C - g * D) * (θ * r) := by ring
  rw [← sub_pos, h, mul_pos_iff_of_pos_right (mul_pos hθ hr), sub_pos]

/-- Repayment threshold for a post-liquidation health factor of at least one when the weighted
seizure per unit repaid is less than one. -/
theorem restores_health_iff {C D θ g r : ℝ} (hD : r < D) (h : θ * g < 1) :
    1 ≤ healthFactorV1 (C - g * r) θ (D - r) 0 ↔ (D - C * θ) / (1 - θ * g) ≤ r := by
  simp only [healthFactorV1, add_zero, le_div_iff₀ (sub_pos.mpr hD), one_mul,
    div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hr <;> linarith only [hr]

/-- At a positive debt with a partial close factor, the accepted order restores health exactly
when the offer, close-factor cap and available collateral each fund the required repayment. -/
theorem accepted_restores_health_iff {offered C D θ f g : ℝ} (hD : 0 < D) (hf : f < 1)
    (hg : 0 < g) (h : θ * g < 1) :
    let r := liquidationRepayment offered C D f g
    let needed := (D - C * θ) / (1 - θ * g)
    1 ≤ healthFactorV1 (C - g * r) θ (D - r) 0 ↔
      needed ≤ offered ∧ needed ≤ f * D ∧ g * needed ≤ C := by
  have hr := (le_liquidationRepayment_iff hg).mp (le_refl (liquidationRepayment offered C D f g))
  have hpartial := hr.2.1.trans_lt (mul_lt_of_lt_one_left hD hf)
  exact (restores_health_iff hpartial h).trans (le_liquidationRepayment_iff hg)

end MathFinLib.DeFi.Aave
