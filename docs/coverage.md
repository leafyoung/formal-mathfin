# Formalization Status

This project distinguishes two claims:

1. **Backend verification coverage:** active Lean code checks successfully.
2. **Faithful theorem formalization:** the checked statement closely matches the course theorem AND the proof is a real derivation, not a structural projection from an axiomatized conclusion.

The first claim is useful engineering evidence. The second is the academic claim. Do not collapse them.

## Status Vocabulary

- `full`: a faithful formal **derivation** of the textbook theorem from its hypotheses. The hypotheses must be encoded honestly (not the conclusion in disguise) and the proof must do real work — `ring`/`simp`/`rfl` on a structure-projection target does NOT qualify.
- `library_wrapper`: the active code directly invokes a named Lean library theorem whose statement matches the benchmark theorem. The library does the real work.
- `reduced_core`: the active code is honest but narrower than the textbook theorem. This includes:
  - Algebraic / analytic / distributional core checks (e.g., a constant-θ MGF identity behind Wald's exponential).
  - Lean specifications where the textbook conclusion is encoded as a structure field and the proof reads it off via projection. The structure pins down the textbook STATEMENT but does not derive the conclusion.
- `placeholder`: active prover code verifies but does not yet encode a meaningful formal statement of the textbook theorem.

For delivery claims, count only:

```text
full + library_wrapper
```

Report `reduced_core` and `placeholder` separately. **Spec-with-axiomatized-conclusion is `reduced_core`, not `full`.**

## Heston characteristic function

An independent pair of continuous Brownian drivers is supplied on a common filtration,
with joint future increments independent of its past. At a finite deterministic horizon,
the constructed log-spot law has an explicit characteristic function at every real frequency.
The initial state is deterministic, the initial variance, mean reversion and long-run variance
are nonnegative, volatility of volatility is positive, and both endpoint correlations are allowed.

| Entry | Mathematical scope |
| --- | --- |
| `mf-heston-characteristic-function` | Existence of a Heston state and the characteristic function of its terminal log-spot law. |
| `mf-heston-linear-flow-real-moment` | At zero terminal variance weight and real exponent strictly between 0 and 1, the constructed transform agrees with `hestonTransform` at carry `r - q`. |
| `sc-ito-two-state-two-drivers` | A two-coordinate Itô formula at a fixed finite horizon, with the stochastic terms given by the integral on the common filtration. The test function has bounded first and second derivatives and uniformly continuous Hessian. Drift and diffusion coefficients have almost surely continuous paths. |
| `sc-stochastic-integral-filtration-lift` | The continuous modification after lifting a natural-filtration kernel represents the same integrator for BrownianMotion's stochastic-integral characterization. |

The linear-flow construction and the explicit little-trap formula give the same characteristic
function. At nonzero frequency the principal square root has positive real part and the
logarithm argument stays in the slit plane for all nonnegative maturities. Riccati uniqueness
identifies both coefficients. At zero frequency both sides equal one. The one-driver
time-dependent two-factor Itô result has its own entry, `sc-thm-7.5.2`.

## Current Audit
### Currency and equity swaps at inception (2026-12-02)

One `full` entry in `benchmarks/interest_rates.json` (`mf-currency-equity-swaps`). The corpus
goes from 935 to 936 entries: 892 full (from 891), 18 library wrappers, 26 reduced cores.

- **`mf-currency-equity-swaps`** (MathFin/Models/Forwards/CurrencyEquitySwaps.lean): the entry's
  theorem is `market_currencySwapForwards_price_zero` — in a finite-state market pricing the
  domestic bond at `zcb r_d 0 (T i)` and the forward claim on the foreign unit at
  `S · zcb r_f 0 (T i)` at every payment date, the schedule of forwards paying the spot less the
  covered-interest-parity forward `fxForward S r_d r_f (T i)` is worth zero
  (`market_covered_interest_parity` at each date, `Contract.value_payFlows` linearity). The
  module also proves the value identity and Hull's two routes: the fixed-for-fixed swap on unit
  foreign principal and domestic principal at spot is worth
  `S · B_f − S · B_d` (`currencySwapValue`) and worth zero exactly when the two domestic values
  agree (`currencySwapValue_eq_zero_iff`, the `zcb` instance
  `currencySwapValue_zcb_eq_zero_iff`); converting each foreign payment at the parity forward
  and discounting domestically equals discounting on the foreign curve and converting at spot
  (`currencySwapForwardRoute_eq_bondRoute`); at par coupons on both curves the swap is worth
  zero for every spot (`currencySwapValue_par_eq_zero`); and the total-return equity swap against the
  floating rate set at reset is worth zero when the index's forward claim prices at spot, the
  index level is nonzero, and the par-floater identity `(1 + δL) · P = 1` holds
  (`market_equitySwap_zero_at_reset`). Cited:
  Hull ch. 7 (the forward-rate and bond routes, Examples 7.2 and 7.3),
  Hull ch. 34 §34.4, Bagaria Def. 7.27. Disclosed out of scope: deterministic curves, finite
  state space, coupon schedules with the principal at `T n`, one daycount and one schedule
  shared by both legs; the cross-currency basis is not modeled. Axioms-clean, `full`.


