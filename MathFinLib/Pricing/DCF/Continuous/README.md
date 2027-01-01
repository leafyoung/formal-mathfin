# WACC in continuous time

The WACC method is familiar from discrete-time valuation. We ask the same
question in continuous time: What is the value of a levered firm that
keeps its debt at a constant fraction of its market value?

## Finite-horizon valuation

Let $X_s=X_s^U=d V_s^U$ denote the unlevered cash flow rate and $H$ the common
liquidation payment at $T$. Here $d$ is the constant payout yield.
We discuss [why we assume a deterministic payout yield](#why-assume-a-deterministic-payout-yield) below.

Under the physical probability measure $P$, we assume that the value of
the unlevered firm follows a geometric Brownian motion (GBM),

$$
V_s^U=V_0^U\exp\left[\left(\mu-\frac{\sigma^2}{2}\right)s+\sigma W_s\right],
$$

where $W$ is a Brownian motion under $P$. The relative price drift $\mu$
and the volatility $\sigma$ are constant. We do not assume that the
value of the levered firm follows a geometric Brownian motion.

For the unlevered firm, the GBM assumption implies that reinvested
wealth discounted at the unlevered cost of capital $k^U=\mu+d$ is a
martingale under $P$. Under the equivalent martingale measure $Q$
introduced below, reinvested wealth discounted at the risk-free rate
$r$ is a martingale. This follows from the martingale property of
discounted gains and the regularity conditions stated below.

Let $\tau$ denote the corporate tax rate, $r$ the risk-free rate and $l$
the debt ratio. All three are constant. For a fixed valuation date
$t\le T$, the theorem `gbmValue_wacc_from_gains` in
[ConstantCoefficientP.lean](ConstantCoefficientP.lean) gives

$$
V_t^L=\int_t^T e^{-(\mu+d-\tau rl)(s-t)} E_t^P[X_s] ds
+e^{-(\mu+d-\tau rl)(T-t)} E_t^P[H].
$$

The formula remains valid when $d=0$ or $d=\tau r l$.

We assume that both firms admit a common equivalent martingale measure $Q$
under which their discounted gains processes are martingales. For either
firm, discounted gains consist of the discounted firm value and the
accumulated discounted cash flows,

$$
G_s^i=e^{-rs}V_s^i+\int_0^s e^{-ru}X_u^i du,
\qquad i\in\{U,L\}.
$$

The valuation formula holds $Q$-almost surely and, by equivalence, $P$-almost surely.
We assume that the cash flow rate of the levered firm is given by

$$
X_s^L=X_s+\tau r l V_s^L.
$$

At the liquidation date $T$, both firms are assumed to have
the same liquidation payment,

$$
V_T^U=V_T^L=H.
$$

We also impose the measurability and integrability conditions needed to
interchange conditional expectations and time integration, as well as
regularity conditions on the versions of the conditional expectations.

We do not define the cost of equity under market-value financing.
Consequently, no weighted-average interpretation of the WACC as in the
discrete-time setting is derived.

For each conditioning date $s$, `HasConditionalFlowVersions` requires a jointly
measurable version of the discounted conditional unlevered price, almost surely
time-integrable on $(s,T]$. Its integral against the yield must represent the
conditional payment increment. Existence of this compatible version is
assumed. We do not require the particular version of the conditional expectation
chosen by Mathlib to have continuous paths. The [argument below](#discounted-gains)
shows how to obtain a continuous version.

For a fixed valuation date $t$, we derive the discounted conditional
expectation of the unlevered firm value under $Q$ as
$q(u)=e^{-r(u-t)}E_t^Q[V_u^U]=e^{-d(u-t)}V_t^U$.
Under the physical probability measure $P$, `gbmValue_condExp` gives
$p(u)=E_t^P[V_u^U]=e^{\mu(u-t)}V_t^U$.

`discounted_gains_conditional_version` proves that the continuous
exponential version of $q(u)$ also gives the conditional integral of every payment
increment. For each end date the gains identity determines that integral
as the difference between the initial discounted value and the conditional
discounted terminal price. The deterministic identity `payout_split`
gives precisely this difference for the exponential version. No continuity
of the initially supplied representative is inferred.

The WACC theorem holds for any version of $p(u)$ whose paths are
almost surely continuous in $u$. We assume that the conditional
expectation of the discounted value of the levered firm,
$y(u)=E_t^Q[e^{-ru}V_u^L]$, also admits a version with almost surely
continuous paths. Furthermore, we assume that the discounted cash flow
rate of the levered firm is jointly measurable and satisfies

$$
E^Q\left[\int_t^T e^{-ru}
\left|d V_u^U+\tau r l V_u^L\right| du\right]<\infty.
$$

Adaptedness and integrability of the cumulative discounted payments
of the unlevered firm follow by subtracting its discounted value
from its discounted gains. The valuation formula holds almost surely
for each fixed valuation date $t$. We do not claim that it holds
simultaneously for all valuation dates outside a single null set.

## Why assume a deterministic payout yield?

In [discrete time](../ProportionalValue.lean), deterministic conditional
cash flow growth and deterministic costs of capital make the value of a
firm proportional to its current cash flow when the terminal ex-payment
value is zero. To see what this suggests for continuous time, consider
an unlevered firm with no separate liquidation payment.

Suppose that $E_t^P[X_s]=X_t e^{g(s-t)}$ and that the expected cash flows
can be discounted at the unlevered cost of capital $k^U$. For constant
$g$ and $k^U$, we obtain

$$
V_t^U=\int_t^T e^{-k^U(s-t)}E_t^P[X_s] ds
=X_t\int_t^T e^{-(k^U-g)(s-t)} ds.
$$

For $t<T$ and $V_t^U\ne 0$, the payout yield $X_t/V_t^U$ is the reciprocal
of the last integral. It is deterministic but generally varies with the
remaining life of the firm.

With a separate liquidation payment, we would also need to know how its
conditional value depends on $X_t$. In the model above we assume directly
that $X_t=d V_t^U$ with constant $d$. The discrete-time argument motivates
this choice (but does not imply it).

Conversely, our assumptions imply the martingale-like growth of
unlevered cash flows familiar from discrete-time DCF theory. Since
$X_s=d V_s^U$, the conditional mean of the unlevered firm value gives

$$
E_t^P[X_s]=d E_t^P[V_s^U]=X_t e^{\mu(s-t)}.
$$

## Proof of the valuation formula

### Discounted gains

An investor who buys the levered firm at $t$ and holds it until $u$
receives the intervening payments and still owns the firm at $u$.
At $u=T$ the remaining value is the liquidation payment $H$.
Since the discounted gains form a martingale under $Q$, we obtain

$$
V_t^L=E_t^Q\left[
\int_t^u e^{-r(s-t)}X_s^L ds+e^{-r(u-t)}V_u^L
\right].
$$

For the unlevered firm, the payment rate is $d V_s^U$. Applying the
same argument and using the conditional payment identity gives

$$
V_t^U=\int_t^u d q(s) ds+q(u).
$$

For fixed $t$, the right-hand side of
$q(u)=V_t^U-\int_t^u d q(s) ds$ provides a continuous version of $q$.
By Fubini's theorem the two versions agree almost everywhere in time
on almost every path. They therefore give the same integral for every
upper limit $u$ on those paths. Differentiating the resulting equation
for the continuous version gives

$$
q'(u)=-d q(u),\qquad q(t)=V_t^U.
$$

Solving this equation yields

$$
q(u)=e^{-d(u-t)}V_t^U.
$$

Recall that $q(u)$ discounts the conditional value of the unlevered
firm to $t$, whereas $y(u)$ discounts the conditional value of the
levered firm to date zero. We therefore multiply $y(u)$ by $e^{rt}$
to express both values at date $t$.

### Market-value financing

At date $s$, the firm's outstanding debt amounts to $l V_s^L$. The tax
deductibility of interest increases the cash flow to investors by
$\tau r l V_s^L$ per unit of time. Substituting $X_s^L=d V_s^U+\tau r l V_s^L$ and interchanging
conditional expectation and integration gives

$$
V_t^L=e^{rt}y(u)+
\int_t^u \left(d q(s)+\tau r l e^{rt}y(s)\right) ds.
$$

For fixed $t$, this equation holds almost surely for each $u\in[t,T]$.
We first take a countable dense subset of $[t,T]$. Outside a single
null set, the equation holds at every point of this subset. Continuity
then extends it to all $u\in[t,T]$. The null set may still depend on $t$.

The integrand is continuous, so the equation makes $y$ differentiable
on the interior of the interval. Differentiating and multiplying
by the integrating factor $e^{\tau r l(u-t)}$ gives

$$
\frac{d}{du}\left(e^{\tau r l(u-t)}e^{rt}y(u)\right)
=-e^{\tau r l(u-t)}d q(u).
$$

Integrating from $t$ to $T$ and using $V_T^L=H$ eliminates the future
debt balances. We obtain

$$
V_t^L=\int_t^T e^{-(r-\tau r l)(s-t)}E_t^Q[X_s] ds
+e^{-(r-\tau r l)(T-t)}E_t^Q[H].
$$

### From risk-neutral to physical expectations

The unlevered cost of capital is $k^U=\mu+d$. The expressions for
$p(s)$ and $q(s)$ in the opening section give

$$
e^{-k^U(s-t)}p(s)=e^{-d(s-t)}V_t^U=q(s).
$$

Multiplying by $d$ gives the corresponding identity for the cash flow
rate $X_s$. At $s=T$ the identity itself applies to $H=V_T^U$.
Substitution in the preceding valuation formula leaves the factor
$e^{\tau r l(s-t)}$ for a payment at $s$ and $e^{\tau r l(T-t)}$ for
the liquidation payment. The discount rate under $P$ is
therefore $k^U-\tau r l$ for both the running cash flows and the
liquidation payment.

Inserting $p(s)=e^{\mu(s-t)}V_t^U$ yields $V_t^L=F(t)V_t^U$, where

$$
F(t)=d\int_t^T e^{(\tau r l-d)(s-t)} ds
+e^{(\tau r l-d)(T-t)}.
$$

At liquidation the integral vanishes and $F(T)=1$.

## Two observations

### The local WACC

We have obtained the WACC as the discount rate applicable to the expected
unlevered cash flows. We now examine how it relates to the instantaneous
change in the value of the levered firm.

Suppose in addition that $V^L=FV^U$ holds as a process identity with
positive prices and differentiable deterministic $F$. The fixed-date theorem alone does
not establish this identity. By the product rule the relative price
drift of the levered firm is $\mu+F'(t)/F(t)$.

Differentiating the expression for $F$ gives
$F'(t)=(d-\tau r l)F(t)-d$. Adding the unlevered cash flow rate per
unit of levered value to the levered price drift yields

$$
k_t^{WACC}=\mu+\frac{F'(t)}{F(t)}+\frac{d}{F(t)}
=\mu+d-\tau r l.
$$

This calculation uses the unlevered cash flow rate $X_t$. Investors in
the levered firm receive payments at rate $X_t+\tau r l V_t^L$. Their instantaneous
expected total return is therefore $k_t^{WACC}+\tau r l=\mu+d$.

### A special case

Suppose the unlevered payout yield equals $\tau r l$. Both exponential
factors in $F(t)$ then equal one. The liquidation payment contributes
$V_t^U$ and the running cash flows contribute $\tau r l(T-t)V_t^U$.
Hence

$$
V_t^L=\left(1+\tau r l(T-t)\right)V_t^U.
$$

## Lean formalization

The proof is organized into six modules.

| Module | Result |
| --- | --- |
| [ContinuousGains.lean](ContinuousGains.lean) | `value_of_flow` relates a firm's value to its remaining value and intervening payments. |
| [ConditionalPayments.lean](ConditionalPayments.lean) | `conditional_payment_integral` interchanges conditional expectation and time integration. |
| [TCFFromGains.lean](TCFFromGains.lean) | `tcf_from_gains` eliminates future levered prices from the conditional valuation equation under $Q$. |
| [ContinuousTCF.lean](ContinuousTCF.lean) | `tcf_cutoff` proves the integrating factor identity with a terminal payment. |
| [FiniteLiquidation.lean](FiniteLiquidation.lean) | `finite_liquidation_from_gains_nnreal` derives the multiple and the WACC formula with liquidation. |
| [ConstantCoefficientP.lean](ConstantCoefficientP.lean) | `gbmValue_wacc_from_gains` proves the valuation formula for a geometric Brownian motion. |

The Brownian assumption in Lean is `IsFilteredPreBrownian`. The proof
does not require continuous sample paths of the chosen Brownian process.
In Lean, the integral of a non-integrable function is defined to be zero.
We therefore state the required integrability assumptions explicitly.

The [example](../../../../MathFinLibExamples/Applications/ContinuousDCF.lean)
derives the special case above from the valuation formula.
The [DCF benchmark](../../../../benchmarks/dcf.json) is
`mf-dcf-continuous-gbm-wacc`.

## References

- Löffler, A. (2004). [Zwei Anmerkungen zu WACC](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf). *Zeitschrift für Betriebswirtschaft* 74, 933–942 (in German), Section C, Theorem 2, equations (11), (12) and (14).
- Miles, J. A. and J. R. Ezzell (1980). The Weighted Average Cost of Capital, Perfect Capital Markets, and Project Life: A Clarification. *Journal of Financial and Quantitative Analysis* 15, 719–730.
