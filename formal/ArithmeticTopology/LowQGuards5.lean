import ArithmeticTopology.LowQGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.LowQGuards
open PronicFixedCells PronicCentralCells LowQGuardCells

theorem q5_link0_lowerV_upperV : lowerV 5 q5c1 < upperV 5 q5c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link0_lowerV_upperS : lowerV 5 q5c1 < upperS 5 q5c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link0_lowerS_upperV : lowerS 5 q5c1 < upperV 5 q5c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link0_lowerS_upperS : lowerS 5 q5c1 < upperS 5 q5c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link1_lowerV_upperV : lowerV 5 q5c2 < upperV 5 q5c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link1_lowerV_upperS : lowerV 5 q5c2 < upperS 5 q5c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link1_lowerS_upperV : lowerS 5 q5c2 < upperV 5 q5c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link1_lowerS_upperS : lowerS 5 q5c2 < upperS 5 q5c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link2_lowerV_upperV : lowerV 5 q5c3 < upperV 5 q5c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link2_lowerV_upperS : lowerV 5 q5c3 < upperS 5 q5c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link2_lowerS_upperV : lowerS 5 q5c3 < upperV 5 q5c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link2_lowerS_upperS : lowerS 5 q5c3 < upperS 5 q5c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link3_lowerV_upperV : lowerV 5 q5c4 < upperV 5 q5c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link3_lowerV_upperS : lowerV 5 q5c4 < upperS 5 q5c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link3_lowerS_upperV : lowerS 5 q5c4 < upperV 5 q5c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link3_lowerS_upperS : lowerS 5 q5c4 < upperS 5 q5c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link4_lowerV_upperV : lowerV 5 q5c5 < upperV 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link4_lowerV_upperS : lowerV 5 q5c5 < upperS 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link4_lowerS_upperV : lowerS 5 q5c5 < upperV 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link4_lowerS_upperS : lowerS 5 q5c5 < upperS 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link5_lowerV_upperV : lowerV 5 q5c6 < upperV 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link5_lowerV_upperS : lowerV 5 q5c6 < upperS 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link5_lowerS_upperV : lowerS 5 q5c6 < upperV 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link5_lowerS_upperS : lowerS 5 q5c6 < upperS 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link6_lowerV_upperV : lowerV 5 q5c7 < upperV 5 q5c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link6_lowerV_upperS : lowerV 5 q5c7 < upperS 5 q5c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link6_lowerS_upperV : lowerS 5 q5c7 < upperV 5 q5c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link6_lowerS_upperS : lowerS 5 q5c7 < upperS 5 q5c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link7_lowerV_upperV : lowerV 5 q5c8 < upperV 5 q5c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link7_lowerV_upperS : lowerV 5 q5c8 < upperS 5 q5c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link7_lowerS_upperV : lowerS 5 q5c8 < upperV 5 q5c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link7_lowerS_upperS : lowerS 5 q5c8 < upperS 5 q5c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link8_lowerV_upperV : lowerV 5 q5c9 < upperV 5 q5c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link8_lowerV_upperS : lowerV 5 q5c9 < upperS 5 q5c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link8_lowerS_upperV : lowerS 5 q5c9 < upperV 5 q5c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link8_lowerS_upperS : lowerS 5 q5c9 < upperS 5 q5c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link9_lowerV_upperV : lowerV 5 q5c10 < upperV 5 q5c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link9_lowerV_upperS : lowerV 5 q5c10 < upperS 5 q5c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link9_lowerS_upperV : lowerS 5 q5c10 < upperV 5 q5c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link9_lowerS_upperS : lowerS 5 q5c10 < upperS 5 q5c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link10_lowerV_upperV : lowerV 5 q5c11 < upperV 5 q5c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link10_lowerV_upperS : lowerV 5 q5c11 < upperS 5 q5c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link10_lowerS_upperV : lowerS 5 q5c11 < upperV 5 q5c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link10_lowerS_upperS : lowerS 5 q5c11 < upperS 5 q5c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link11_lowerV_upperV : lowerV 5 q5c12 < upperV 5 q5c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link11_lowerV_upperS : lowerV 5 q5c12 < upperS 5 q5c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link11_lowerS_upperV : lowerS 5 q5c12 < upperV 5 q5c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link11_lowerS_upperS : lowerS 5 q5c12 < upperS 5 q5c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link12_lowerV_upperV : lowerV 5 q5c13 < upperV 5 q5c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link12_lowerV_upperS : lowerV 5 q5c13 < upperS 5 q5c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link12_lowerS_upperV : lowerS 5 q5c13 < upperV 5 q5c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link12_lowerS_upperS : lowerS 5 q5c13 < upperS 5 q5c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link13_lowerV_upperV : lowerV 5 q5c14 < upperV 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link13_lowerV_upperS : lowerV 5 q5c14 < upperS 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link13_lowerS_upperV : lowerS 5 q5c14 < upperV 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link13_lowerS_upperS : lowerS 5 q5c14 < upperS 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link14_lowerV_upperV : lowerV 5 q5c15 < upperV 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link14_lowerV_upperS : lowerV 5 q5c15 < upperS 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link14_lowerS_upperV : lowerS 5 q5c15 < upperV 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link14_lowerS_upperS : lowerS 5 q5c15 < upperS 5 q5c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link15_lowerV_upperV : lowerV 5 q5c16 < upperV 5 q5c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link15_lowerV_upperS : lowerV 5 q5c16 < upperS 5 q5c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link15_lowerS_upperV : lowerS 5 q5c16 < upperV 5 q5c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link15_lowerS_upperS : lowerS 5 q5c16 < upperS 5 q5c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link16_lowerV_upperV : lowerV 5 q5c17 < upperV 5 q5c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link16_lowerV_upperS : lowerV 5 q5c17 < upperS 5 q5c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link16_lowerS_upperV : lowerS 5 q5c17 < upperV 5 q5c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link16_lowerS_upperS : lowerS 5 q5c17 < upperS 5 q5c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link17_lowerV_upperV : lowerV 5 q5c18 < upperV 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link17_lowerV_upperS : lowerV 5 q5c18 < upperS 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link17_lowerS_upperV : lowerS 5 q5c18 < upperV 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_link17_lowerS_upperS : lowerS 5 q5c18 < upperS 5 q5c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_return_domain_upperV : (-2/3:ℝ)<upperV 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

theorem q5_return_domain_upperS : (-2/3:ℝ)<upperS 5 q5c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]

end ArithmeticTopology.LowQGuards
#print axioms ArithmeticTopology.LowQGuards.q5_link0_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link0_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link0_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link0_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link1_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link1_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link1_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link1_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link2_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link2_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link2_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link2_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link3_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link3_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link3_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link3_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link4_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link4_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link4_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link4_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link5_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link5_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link5_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link5_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link6_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link6_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link6_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link6_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link7_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link7_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link7_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link7_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link8_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link8_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link8_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link8_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link9_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link9_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link9_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link9_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link10_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link10_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link10_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link10_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link11_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link11_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link11_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link11_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link12_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link12_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link12_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link12_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link13_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link13_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link13_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link13_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link14_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link14_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link14_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link14_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link15_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link15_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link15_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link15_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link16_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link16_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link16_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link16_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link17_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link17_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_link17_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_link17_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q5_return_domain_upperV
#print axioms ArithmeticTopology.LowQGuards.q5_return_domain_upperS
