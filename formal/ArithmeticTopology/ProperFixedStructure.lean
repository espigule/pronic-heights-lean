import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

theorem fixed_interval_order : 0 < (25-(1349/500)*5-1:ℝ) := by norm_num

theorem fixed_radial_margin : 0 < (5/2-5/4:ℝ) := by norm_num

theorem fixed_positive_k : 0 < (609/1000:ℝ) := by norm_num

theorem fixed_connector_order : 0 < (1+609/1000-1931/1250-241/5000:ℝ) := by norm_num

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_interval_order
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_radial_margin
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_positive_k
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_connector_order
