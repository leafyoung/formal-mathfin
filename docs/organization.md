# How the library is organized

The common objects are **dated payoffs and admissible trading gains**. A market specifies the
information available to traders, which gains they can achieve, and which events count as null.
Valuation, risk and portfolio choice ask different questions about those objects. Each has a dual
description, but its dual laws need not be the laws of the other two. MathFinLib is organized
around those questions and the theorems that connect them. The design and its reasons are in
[`specs/2026-11-08-chain-design.md`](specs/2026-11-08-chain-design.md); the structure is stated
once in [`taxonomy.toml`](taxonomy.toml), and the module tree, the blueprint, the issue labels,
the documentation site and the program tree all read it.

## The trunk: contracts, information and trading gains

A **position** is a random payoff, possibly paid at several dates, written in a payoff language
(`Contract`) that mentions no measure and no model. The reference-law market (`Market`) is a
filtered space with traded assets and a positive numéraire. Its **pricing measures**
(`Market.IsPricingMeasure`) are equivalent to the reference measure up to the horizon and make
the deflated assets martingales. `Market.price` values the contract's deflated cash flows under
a chosen law; it is not a claim that every law gives the same value. For a fixed-dated contract,
the law of the observations determines this price (`price_eq_of_map_observation_eq`). It does
not determine the attainable trading gains or the exercise opportunities.

The **fundamental theorems** sit on the trunk as well, because they are what makes the pricing
measures its object rather than an assumption: no arbitrage is the existence of an equivalent
martingale measure (`ftap_discrete` on a finite space, by Stiemke's lemma;
`Market.noArbitrage_iff_exists_isPricingMeasure` for finitely many assets on a fixed grid).
On a finite space with full support, full terminal information and no arbitrage, completeness
is equivalent to uniqueness of the martingale measure (`ftap_two`).

The discounted gains of a dividend-paying asset connect the FTAP to the [DCF recursion](../MathFinLib/Pricing/DCF/README.md#1-market-values-and-risk-neutral-pricing).
`DCF.priceAt_eq_of_discountedGains` then identifies the ex-payment DCF value with the
conditional price of a contract representing the remaining payments and continuation value.
In the semistatic branch, `calibratedMartingaleMeasures` adds a prescribed terminal law to
the equivalent martingale measure, so that it prices the stock gain and the static payoff.
The market-to-transport theorem (`Market.IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall`)
sends a unit-numéraire pricing law that fits all strikes to path-payoff bounds, even when traders
have more information than the stock's own filtration. The input is an already calibrated law,
not a theorem that one exists. `CalibrationProblem`, by contrast, prescribes laws and conditional
means without requiring equivalence to a reference measure. A nondominated market specifies its
null events by a family of priors rather than by one reference probability.

## Three questions, three dual domains

| primal object | dual object | connection proved in the library |
|---|---|---|
| admissible trading gains and a liability to hedge | pricing or calibrated laws satisfying the trading and quote restrictions of that market | grid FTAP and one-period market superhedging (`Market.superhedgingPrice_isLUB_price_onGrid`); under no arbitrage with finitely many assets and dates, superhedging over equivalent martingale measures integrating the claim (`predictablySuperhedges_const_iff_forall_integral_le`) |
| the losses accepted by a risk measure | scenarios absolutely continuous with respect to the reference probability, not necessarily equivalent to it or fair for trading; convex risk charges a scenario penalty | bounded-loss Fatou representations (`delbaen_representation`, `convexRisk_representation`); with linear gains on a finite space, hedged coherent risk retains just the scenarios giving zero mean to every gain (`hedgedRisk_isLUB`) |
| feasible terminal wealth and expected utility | a marginal-utility density or an element of the relevant utility dual domain, not the whole pricing family | with trivial initial information and expected utility finite in a neighbourhood of the candidate, one-period optimality identifies the normalised marginal utility with the density of an equivalent martingale measure (`OnePeriodVector.isOptimalPortfolio_iff_isEMM`); the continuous-time utility result instead optimizes over a bipolar of pricing densities (`exists_optimal_localizedGain`) |

The three questions (what a position is worth, how dangerous it is, whether to hold it) are the
[limbs](glossary.md#limb); the dualities are where they meet, and the library calls those
theorems [joints](glossary.md#joint), or bridges between limbs. For example,
[`HedgedShortfallCapital`](../MathFinLibExamples/Applications/HedgedShortfallCapital.lean) has an
optimal scenario assigning zero mass to a possible state. Requiring equivalence would discard that
optimizer. In [`ExerciseInformationGap`](../MathFinLibExamples/Applications/ExerciseInformationGap.lean),
calibrated native-filtration exercise values are all `1`, the least hedge costs `3/2`, and the
calibrated supremum on the exercise-time product is `3/2` but is not attained by an equivalent law.
The admissible information, not just the stock law and quote, determines what is being priced.

Not everything should be forced through a market: a value at risk is a quantile of a law, a Sharpe
ratio is a ratio of moments, a Markowitz frontier is a quadratic programme. Such cells declare
that they stand alone and say how their object reads in a market.

## How connected it is

The library measures connection from statements only (`tools/verify/chain_reach.py`, reported on
every build). A finance theorem is one step from the trunk when its statement mentions a market
object, two steps when it mentions an object one step away, and so on. Renaming, moving or
relabelling changes nothing; only a theorem does. The site's
[program tree](https://formal-applied-math.github.io/mathfinlib/tree.html) draws every result
at its measured height, and its
[markets page](https://formal-applied-math.github.io/mathfinlib/joints.html) lists, for each
model family, the theorem that prices it as a market. The counts are ratchets: a build fails if
one gets worse.

A missing link is stated as a [frontier](glossary.md#frontier) node, carried by an issue: a
**market statement** proves a model family is a market, a **bridge between limbs** joins two
limbs. The program tree draws each as a dashed dot between the parts it would join.

## The bridges between limbs

| bridge | limbs | status |
|---|---|---|
| Marginal utility at an interior optimum gives a pricing density. | choice, valuation | one-period utility with the hypotheses above (`OnePeriodVector.isOptimalPortfolio_iff_isEMM`); at a first-order stationary portfolio of a complete market on a finite sample space, `u'(W)` is the stochastic discount factor up to a positive constant (`Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary`) |
| CAPM and the Hansen–Jagannathan bound follow from the stochastic discount factor. | choice, valuation | Hansen–Jagannathan for an asset of a market with a pricing measure whose initial price is deterministic and nonzero, with square-integrable return and discount factor and a riskless return (`Market.IsPricingMeasure.abs_sharpeRatio_le`); the security market line when the discount factor is affine in a market return (`Market.IsPricingMeasure.capm_of_affine_sdf`) |
| The log-optimal portfolio is the numéraire portfolio. | choice, valuation | for log utility on a finite complete market, the prices deflated by a stationary log wealth are martingales in one period (optimality itself is not proved) (`Market.IsPricingMeasure.integral_div_logOptimal_mul`); a two-outcome Kelly market consumes this result (`kellyMarket_numeraire_portfolio`); in the Black–Scholes market the bank account and the stock in units of the log-optimal wealth are martingales (`LogOptimalNumeraire.martingale_bank_div_fractionWealth`, `LogOptimalNumeraire.martingale_stock_div_fractionWealth`) |
| The superhedging price is coherent risk after hedging a worst-case loss. | valuation, risk | `hedgedRisk_worstCase_isLUB` specializes `hedgedRisk_isLUB`; `Market.exists_coherentRisk_eq_superPrice` represents the upper price of deflated cash flows, without asserting hedge attainment |
| A premium principle is a risk-loaded price; the Esscher premium is a price under the Esscher measure. | valuation, risk | the Esscher tilt is a pricing measure of the insured market, under which the loss is worth its Esscher premium (`price_insuredMarket_tilted`) |

Convex duality connects hedging, acceptance and utility. The pricing-moment and discount-factor
bounds use different arguments. [`mathematical-architecture.md`](mathematical-architecture.md)
traces the methods across the library.

## Kinds of randomness: the model families

A model family is a kind of randomness, with its own state variables and its own sources of
tractability. It is a second axis, not a question, because one family serves several questions.
A default model prices a credit default swap (valuation) and gives the loss distribution of a
credit portfolio (risk). A model of claims gives premiums and ruin probabilities.

| family | what is random |
|---|---|
| trees | finitely many states, binomial paths |
| Gaussian diffusions | Black–Scholes, Bachelier, Brownian markets |
| volatility | local, stochastic and rough volatility; the smile |
| jumps | compound Poisson and Lévy |
| term structures | interest rates, FX, futures and commodity forward curves |
| default | structural and intensity models of default |
| mortality and claims | lifetimes, claim counts and sizes |
| market mechanisms | order books, automated market makers, lending protocols |
| model-free | a class of admissible laws, not a single chosen model: static replication, calibration and robust bounds |

Insurance, decentralized finance and market microstructure are families, not separate subjects.
A life annuity is valued, a ruin probability measures risk, and a Kyle equilibrium is a choice
under asymmetric information. Each family has a colour on the tree and a page on the
documentation site that gathers it across the three questions.

## The tools

- **Probability:**
  - discrete-time martingales and optimal stopping;
  - continuous martingales;
  - Brownian calculus (the Itô integral and formula, Girsanov, martingale representation,
    Feynman–Kac, stochastic differential equations);
  - jumps;
  - Gaussian analysis and laws;
  - dependence and copulas;
  - convex analysis.
- **Statistics:** estimation, empirical distribution functions, performance statistics,
  backtesting and credibility. Every question consumes estimates, so statistics is a tool rather
  than a question.

Each concept has one home. Girsanov's theorem lives in Brownian calculus, and the exponential tilt
of a Gaussian law is its marginal at a single time. Feynman–Kac lives in Brownian calculus, and
the heat kernel is its constant-coefficient case.

## Finding things

- A module's directory is its place: `Contracts/` and `Pricing/` hold the trunk and arbitrage
  theory, `Models/` the model families, `Choice/` and `Risk/` their limbs, `Probability/` the
  tools. `docs/taxonomy.toml` assigns every module to one cell; where a directory does not yet
  match (statistics modules under `Choice/Performance`, the static no-arbitrage theory under
  `Models/ModelFree`), the taxonomy says where it belongs.
- A [blueprint](glossary.md#blueprint) node is a landmark (a definition or theorem with a textbook name, at the generality
  proved), a bridge between limbs, a market statement for a model family, or a definition several
  limbs share. A frontier node is stated and not proved; a frontier node with a `lean` field is
  stated in Lean in `MathFinLibFrontier/`, closed by `sorry`. The field's open problems are catalogued
  in [`research-problems/`](research-problems/README.md).
- An issue carries the cell and the family of the blueprint node it advances (`area:`,
  `family:`), written by the blueprint-sync bot.
- The [documentation site](https://formal-applied-math.github.io/mathfinlib/) has a page per
  cell, and the program tree draws the structure at its measured height.
