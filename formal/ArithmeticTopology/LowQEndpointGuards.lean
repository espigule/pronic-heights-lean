import ArithmeticTopology.LowQGuardCells
import ArithmeticTopology.PronicLowOuterThresholds

noncomputable section
set_option maxHeartbeats 0
namespace ArithmeticTopology.LowQEndpointGuards
open PronicFixedCells LowQGuardCells

theorem q4_left_lowerV : lowerV 4 q4c1 < -(4:ℝ)^3*PronicLowOuterThresholds.Wlo 4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c1]

theorem q4_left_lowerS : lowerS 4 q4c1 < -(4:ℝ)^3*PronicLowOuterThresholds.Wlo 4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c1]

theorem q4_middle_upperV : 0 < upperV 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c16]

theorem q4_middle_upperS : 0 < upperS 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c16]

theorem q4_middle_lowerV : lowerV 4 q4c16 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c16]

theorem q4_middle_lowerS : lowerS 4 q4c16 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c16]

theorem q4_right_upperV : (4:ℝ)^3*PronicLowOuterThresholds.Ulo 4 < upperV 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c19]

theorem q4_right_upperS : (4:ℝ)^3*PronicLowOuterThresholds.Ulo 4 < upperS 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c19]

theorem q4_half_14 : (-1/2:ℝ)<lowerV 4 q4c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c14]

theorem q4_half_15 : (-1/2:ℝ)<lowerV 4 q4c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c15]

theorem q4_half_16 : (-1/2:ℝ)<lowerV 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q4c16]

theorem q5_left_lowerV : lowerV 5 q5c1 < -(5:ℝ)^3*PronicLowOuterThresholds.Wlo 5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c1]

theorem q5_left_lowerS : lowerS 5 q5c1 < -(5:ℝ)^3*PronicLowOuterThresholds.Wlo 5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c1]

theorem q5_middle_upperV : 0 < upperV 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c14]

theorem q5_middle_upperS : 0 < upperS 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c14]

theorem q5_middle_lowerV : lowerV 5 q5c14 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c14]

theorem q5_middle_lowerS : lowerS 5 q5c14 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c14]

theorem q5_right_upperV : (5:ℝ)^3*PronicLowOuterThresholds.Ulo 5 < upperV 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c17]

theorem q5_right_upperS : (5:ℝ)^3*PronicLowOuterThresholds.Ulo 5 < upperS 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c17]

theorem q5_half_8 : (-1/2:ℝ)<lowerV 5 q5c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c8]

theorem q5_half_9 : (-1/2:ℝ)<lowerV 5 q5c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c9]

theorem q5_half_10 : (-1/2:ℝ)<lowerV 5 q5c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c10]

theorem q5_half_11 : (-1/2:ℝ)<lowerV 5 q5c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c11]

theorem q5_half_12 : (-1/2:ℝ)<lowerV 5 q5c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c12]

theorem q5_half_13 : (-1/2:ℝ)<lowerV 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c13]

theorem q5_half_14 : (-1/2:ℝ)<lowerV 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q5c14]

theorem q6_left_lowerV : lowerV 6 q6c1 < -(6:ℝ)^3*PronicLowOuterThresholds.Wlo 6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c1]

theorem q6_left_lowerS : lowerS 6 q6c1 < -(6:ℝ)^3*PronicLowOuterThresholds.Wlo 6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c1]

theorem q6_middle_upperV : 0 < upperV 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c16]

theorem q6_middle_upperS : 0 < upperS 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c16]

theorem q6_middle_lowerV : lowerV 6 q6c16 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c16]

theorem q6_middle_lowerS : lowerS 6 q6c16 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c16]

theorem q6_right_upperV : (6:ℝ)^3*PronicLowOuterThresholds.Ulo 6 < upperV 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c19]

theorem q6_right_upperS : (6:ℝ)^3*PronicLowOuterThresholds.Ulo 6 < upperS 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c19]

theorem q6_half_8 : (-1/2:ℝ)<lowerV 6 q6c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c8]

theorem q6_half_9 : (-1/2:ℝ)<lowerV 6 q6c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c9]

theorem q6_half_10 : (-1/2:ℝ)<lowerV 6 q6c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c10]

theorem q6_half_11 : (-1/2:ℝ)<lowerV 6 q6c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c11]

theorem q6_half_12 : (-1/2:ℝ)<lowerV 6 q6c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c12]

theorem q6_half_13 : (-1/2:ℝ)<lowerV 6 q6c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c13]

theorem q6_half_14 : (-1/2:ℝ)<lowerV 6 q6c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c14]

theorem q6_half_15 : (-1/2:ℝ)<lowerV 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c15]

theorem q6_half_16 : (-1/2:ℝ)<lowerV 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q6c16]

theorem q7_left_lowerV : lowerV 7 q7c1 < -(7:ℝ)^3*PronicLowOuterThresholds.Wlo 7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c1]

theorem q7_left_lowerS : lowerS 7 q7c1 < -(7:ℝ)^3*PronicLowOuterThresholds.Wlo 7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c1]

theorem q7_middle_upperV : 0 < upperV 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c14]

theorem q7_middle_upperS : 0 < upperS 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c14]

theorem q7_middle_lowerV : lowerV 7 q7c14 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c14]

theorem q7_middle_lowerS : lowerS 7 q7c14 < 0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c14]

theorem q7_right_upperV : (7:ℝ)^3*PronicLowOuterThresholds.Ulo 7 < upperV 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c17]

theorem q7_right_upperS : (7:ℝ)^3*PronicLowOuterThresholds.Ulo 7 < upperS 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c17]

theorem q7_half_9 : (-1/2:ℝ)<lowerV 7 q7c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c9]

theorem q7_half_10 : (-1/2:ℝ)<lowerV 7 q7c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c10]

theorem q7_half_11 : (-1/2:ℝ)<lowerV 7 q7c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c11]

theorem q7_half_12 : (-1/2:ℝ)<lowerV 7 q7c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c12]

theorem q7_half_13 : (-1/2:ℝ)<lowerV 7 q7c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c13]

theorem q7_half_14 : (-1/2:ℝ)<lowerV 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,LowQGuardCells.U,LowQGuardCells.W,LowQGuardCells.R,LowQGuardCells.inverseIter,LowQGuardCells.inverseB,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,PronicLowOuterThresholds.Wlo,PronicLowOuterThresholds.Ulo,q7c14]

end ArithmeticTopology.LowQEndpointGuards
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_left_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_left_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_middle_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_middle_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_middle_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_middle_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_right_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_right_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_half_14
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_half_15
#print axioms ArithmeticTopology.LowQEndpointGuards.q4_half_16
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_left_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_left_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_middle_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_middle_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_middle_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_middle_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_right_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_right_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_8
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_9
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_10
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_11
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_12
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_13
#print axioms ArithmeticTopology.LowQEndpointGuards.q5_half_14
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_left_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_left_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_middle_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_middle_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_middle_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_middle_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_right_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_right_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_8
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_9
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_10
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_11
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_12
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_13
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_14
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_15
#print axioms ArithmeticTopology.LowQEndpointGuards.q6_half_16
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_left_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_left_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_middle_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_middle_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_middle_lowerV
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_middle_lowerS
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_right_upperV
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_right_upperS
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_9
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_10
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_11
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_12
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_13
#print axioms ArithmeticTopology.LowQEndpointGuards.q7_half_14
