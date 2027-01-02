import MathFinLib.Models.BlackScholes.Formula

-- The draft claims a price from an analytic expression alone, without a pricing measure.
noncomputable def selftest_callPrice (S K σ T : ℝ) := MathFinLib.bsCallFormula K 0 σ S T

theorem selftest_offtrunk (S K σ T : ℝ) :
    selftest_callPrice S K σ T = MathFinLib.bsCallFormula K 0 σ S T := rfl
