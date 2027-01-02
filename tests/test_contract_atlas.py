"""docs/contracts.toml, the contract atlas (docs/specs/2026-12-04-contract-atlas-design.md), is
held to the sources: every contract the library writes sits in a row, every name a row cites
exists, and the matrix reads pricing theorems off the declaration index."""

import json

from tools.verify import contract_atlas as ca
from tools.verify.decl_index import DeclIndex


def test_the_atlas_holds_against_the_library():
    problems = ca.check()
    assert not problems, "\n".join(problems)


def test_atlas_retains_original_catalog_and_first_extensions():
    rows = ca.load()["contracts"]
    # Numbers are permanent; an appended row may belong to any existing class.
    assert rows[99]["id"] == "event-contract"
    assert {
        "lp-divergence-insurance", "vault-principal-and-yield", "pool-reserve-income",
        "utilization-rate-collar", "fixed-funding-swap", "swap-token-delivery",
        "routed-fill-rebate", "liquidator-position", "treasury-lp-fee-claim", "participation-note",
        "reverse-convertible", "buffered-participation-note",
    } <= {r["id"] for r in rows[100:]}


def _defs(tmp_path, src: str) -> dict[str, str]:
    p = tmp_path / "M.lean"
    p.write_text(src, encoding="utf-8")
    return ca._file_contract_defs(p)


def test_the_scanner_reads_codomains_not_mentions(tmp_path):
    src = """namespace MathFinLib.Contracts
noncomputable def europeanCall (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.obs () T) (.const K)) (.const 0))
def Payoff.obsMax {ι : Type*} (i : ι) (t : ℝ≥0) : List ℝ≥0 → Payoff ι
  | [] => .obs i t
  | s :: l => .max (.obs i s) (Payoff.obsMax i t l)
noncomputable def price (c : Contract Unit) : ℝ := 0
private noncomputable def hidden : Contract Unit := .zero
noncomputable def legs (n : ℕ)
    (t : ℕ → ℝ≥0) : Contract Unit := .zero
noncomputable def shortLog (T : ℝ≥0) : MathFinLib.Contracts.TerminalClaim Unit :=
  TerminalClaim.onAsset () T (fun x ↦ -Real.log x) Real.measurable_log.neg
def logMaturity (c : TerminalClaim Unit) : ℝ≥0 := c.maturity
end MathFinLib.Contracts
"""
    assert set(_defs(tmp_path, src)) == {"MathFinLib.Contracts.europeanCall",
                                         "MathFinLib.Contracts.Payoff.obsMax",
                                         "MathFinLib.Contracts.legs",
                                         "MathFinLib.Contracts.shortLog"}


def test_check_reports_an_unlisted_contract_and_a_stale_name():
    atlas = dict(classes=[{"key": "linear"}], helpers=[], contracts=[
        dict(n=1, id="zcb", name="Zero-coupon bond", **{"class": "linear"}, pays="1 at T",
             status=["W"], lean=["MathFinLib.Contracts.gone"], targets="—",
             library=["MathFinLib.nothing"], nodes=["thm:x", "frontier:thm:y", "new:thm:z"])])
    defs = {"MathFinLib.Contracts.forward": "MathFinLib/Contracts/Instruments/Options.lean"}
    problems = ca.check(atlas, defs, decls={}, labels=({"thm:x"}, {"thm:y"}))
    text = "\n".join(problems)
    assert "MathFinLib.Contracts.gone, which is not" in text
    assert "MathFinLib.nothing, which MathFinLib/ does not declare" in text
    assert "MathFinLib.Contracts.forward" in text and "no row" in text
    assert "thm:x" not in text and "thm:y" not in text and "thm:z" not in text


def test_the_matrix_places_a_price_by_the_family_of_its_module(tmp_path):
    def rec(name, module, typ, uses, subjects=()):
        return {"name": name, "kind": "theorem", "module": module, "line": 1, "type": typ,
                "type_hash": name, "uses": uses, "price_subjects": subjects}
    decls = [
        rec("MathFinLib.Contracts.BlackScholes.price_call", "MathFinLib.Models.BlackScholes.Market",
            "∀ M Q, M.price Q (MathFinLib.Contracts.europeanCall K T) = 0",
            ["MathFinLib.Market.price", "MathFinLib.Contracts.europeanCall"],
            ["MathFinLib.Contracts.europeanCall"]),
        rec("MathFinLib.value_call_of_martingale", "MathFinLib.Pricing.Parity",
            "MathFinLib.Contracts.Contract.value Q D X (MathFinLib.Contracts.europeanCall K T) = 0",
            ["MathFinLib.Contracts.Contract.value", "MathFinLib.Contracts.europeanCall"],
            ["MathFinLib.Contracts.europeanCall"]),
        rec("MathFinLib.tenor", "MathFinLib.Models.Rates.Tenor",
            "g.price (MathFinLib.Contracts.europeanCall K T) = 0",
            ["MathFinLib.TenorGrid.price", "MathFinLib.Contracts.europeanCall"]),
        rec("MathFinLib.Market.conditional_call_mark", "MathFinLib.Pricing.ExerciseCashflows",
            "M.cumDividendPriceAt Q t (MathFinLib.Contracts.europeanCall K T) = p",
            ["MathFinLib.Market.cumDividendPriceAt", "MathFinLib.Contracts.europeanCall"],
            ["MathFinLib.Contracts.europeanCall"]),
        rec("MathFinLib.call_price_only_in_premise", "MathFinLib.Pricing.Parity",
            "M.price Q (MathFinLib.Contracts.europeanCall K T) = p → p = p",
            ["MathFinLib.Market.price", "MathFinLib.Contracts.europeanCall"]),
        rec("MathFinLib.Market.isGreatest_swingCashflows", "MathFinLib.Pricing.RefractionCashflows",
            "IsGreatest {p | ∃ D, HasCashflows.valueOf Q M.deflator M.asset "
            "(fun ω ↦ MathFinLib.Contracts.swingCashflows t a N (D ω)) = p} v",
            ["MathFinLib.Contracts.HasCashflows.valueOf", "MathFinLib.Contracts.swingCashflows"],
            ["MathFinLib.Contracts.swingCashflows"]),
        rec("MathFinLib.Market.other", "MathFinLib.Pricing.RefractionCashflows",
            "Model.valueOf (MathFinLib.Contracts.swingCashflows t a N D) = p",
            ["MathFinLib.Model.valueOf", "MathFinLib.Contracts.swingCashflows"]),
    ]
    path = tmp_path / "idx.json"
    path.write_text(json.dumps({"toolchain": "t", "decls": decls}), encoding="utf-8")
    atlas = dict(classes=[], helpers=[], contracts=[
        dict(n=12, name="European call", lean=["MathFinLib.Contracts.europeanCall"]),
        dict(n=57, name="Swing option", lean=["MathFinLib.Contracts.swingCashflows"])])
    matrix = ca.matrix(DeclIndex.load(path), atlas)
    assert matrix[12] == {"diffusions": ["MathFinLib.Contracts.BlackScholes.price_call"],
                          ca.GENERAL: ["MathFinLib.Market.conditional_call_mark",
                                       "MathFinLib.value_call_of_martingale"]}
    assert matrix[57] == {ca.GENERAL: ["MathFinLib.Market.isGreatest_swingCashflows"]}


def test_cashflow_claim_is_not_credited_with_prices_of_other_contracts(tmp_path):
    typ = "MathFinLib.Contracts.CreditLinkedNote"
    instance = typ + ".instHasCashflows"
    price = "MathFinLib.Market.price"
    decls = [
        dict(name="actual", kind="theorem", module="MathFinLib.Pricing.CreditLinkedDebt",
             type=f"∀ (c : {typ}), M.price Q c = p", type_hash="actual",
             uses=[price, instance], type_uses=[price, instance],
             price_subjects=[instance]),
        dict(name="deferred", kind="theorem", module="MathFinLib.Pricing.CreditLinkedDebt",
             type=f"∀ (c : {typ}), M.price Q (c.maturityRecoveryNote) = p",
             type_hash="deferred", uses=[price, instance], type_uses=[price]),
        dict(name="mixed_premise", kind="theorem", module="MathFinLib.Pricing.CreditLinkedDebt",
             type=f"∀ (c : {typ}), Integrable (M.cashflowPV c) Q → "
                  "M.price Q (c.maturityRecoveryNote) = p",
             type_hash="mixed", uses=[price, instance], type_uses=[price, instance],
             price_subjects=["MathFinLib.Contracts.instHasCashflowsContract"]),
    ]
    path = tmp_path / "idx.json"
    path.write_text(json.dumps({"toolchain": "t", "decls": decls}), encoding="utf-8")
    atlas = dict(contracts=[dict(n=78, cashflow={"type": typ, "instance": instance})])
    assert ca.matrix(DeclIndex.load(path), atlas) == {78: {ca.GENERAL: ["actual"]}}
