import ArithmeticTopology.BivariateTraceChecker

/-! Decidable equality permits individual homogeneous state transitions to be
checked before the four terminal margins, keeping kernel replay bounded. -/
namespace ArithmeticTopology
deriving instance DecidableEq for BivariateTraceChecker.State
end ArithmeticTopology
