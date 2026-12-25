import ArithmeticTopology.LowQGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.LowQGuards
open PronicFixedCells PronicCentralCells LowQGuardCells

theorem q7_link0_lowerV_upperV : lowerV 7 q7c1 < upperV 7 q7c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link0_lowerV_upperS : lowerV 7 q7c1 < upperS 7 q7c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link0_lowerS_upperV : lowerS 7 q7c1 < upperV 7 q7c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link0_lowerS_upperS : lowerS 7 q7c1 < upperS 7 q7c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link1_lowerV_upperV : lowerV 7 q7c2 < upperV 7 q7c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link1_lowerV_upperS : lowerV 7 q7c2 < upperS 7 q7c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link1_lowerS_upperV : lowerS 7 q7c2 < upperV 7 q7c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link1_lowerS_upperS : lowerS 7 q7c2 < upperS 7 q7c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link2_lowerV_upperV : lowerV 7 q7c3 < upperV 7 q7c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link2_lowerV_upperS : lowerV 7 q7c3 < upperS 7 q7c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link2_lowerS_upperV : lowerS 7 q7c3 < upperV 7 q7c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link2_lowerS_upperS : lowerS 7 q7c3 < upperS 7 q7c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link3_lowerV_upperV : lowerV 7 q7c4 < upperV 7 q7c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link3_lowerV_upperS : lowerV 7 q7c4 < upperS 7 q7c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link3_lowerS_upperV : lowerS 7 q7c4 < upperV 7 q7c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link3_lowerS_upperS : lowerS 7 q7c4 < upperS 7 q7c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link4_lowerV_upperV : lowerV 7 q7c5 < upperV 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link4_lowerV_upperS : lowerV 7 q7c5 < upperS 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link4_lowerS_upperV : lowerS 7 q7c5 < upperV 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link4_lowerS_upperS : lowerS 7 q7c5 < upperS 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link5_lowerV_upperV : lowerV 7 q7c6 < upperV 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link5_lowerV_upperS : lowerV 7 q7c6 < upperS 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link5_lowerS_upperV : lowerS 7 q7c6 < upperV 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link5_lowerS_upperS : lowerS 7 q7c6 < upperS 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link6_lowerV_upperV : lowerV 7 q7c7 < upperV 7 q7c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link6_lowerV_upperS : lowerV 7 q7c7 < upperS 7 q7c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link6_lowerS_upperV : lowerS 7 q7c7 < upperV 7 q7c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link6_lowerS_upperS : lowerS 7 q7c7 < upperS 7 q7c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link7_lowerV_upperV : lowerV 7 q7c8 < upperV 7 q7c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link7_lowerV_upperS : lowerV 7 q7c8 < upperS 7 q7c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link7_lowerS_upperV : lowerS 7 q7c8 < upperV 7 q7c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link7_lowerS_upperS : lowerS 7 q7c8 < upperS 7 q7c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link8_lowerV_upperV : lowerV 7 q7c9 < upperV 7 q7c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link8_lowerV_upperS : lowerV 7 q7c9 < upperS 7 q7c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link8_lowerS_upperV : lowerS 7 q7c9 < upperV 7 q7c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link8_lowerS_upperS : lowerS 7 q7c9 < upperS 7 q7c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link9_lowerV_upperV : lowerV 7 q7c10 < upperV 7 q7c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link9_lowerV_upperS : lowerV 7 q7c10 < upperS 7 q7c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link9_lowerS_upperV : lowerS 7 q7c10 < upperV 7 q7c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link9_lowerS_upperS : lowerS 7 q7c10 < upperS 7 q7c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link10_lowerV_upperV : lowerV 7 q7c11 < upperV 7 q7c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link10_lowerV_upperS : lowerV 7 q7c11 < upperS 7 q7c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link10_lowerS_upperV : lowerS 7 q7c11 < upperV 7 q7c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link10_lowerS_upperS : lowerS 7 q7c11 < upperS 7 q7c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link11_lowerV_upperV : lowerV 7 q7c12 < upperV 7 q7c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link11_lowerV_upperS : lowerV 7 q7c12 < upperS 7 q7c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link11_lowerS_upperV : lowerS 7 q7c12 < upperV 7 q7c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link11_lowerS_upperS : lowerS 7 q7c12 < upperS 7 q7c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link12_lowerV_upperV : lowerV 7 q7c13 < upperV 7 q7c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link12_lowerV_upperS : lowerV 7 q7c13 < upperS 7 q7c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link12_lowerS_upperV : lowerS 7 q7c13 < upperV 7 q7c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link12_lowerS_upperS : lowerS 7 q7c13 < upperS 7 q7c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link13_lowerV_upperV : lowerV 7 q7c14 < upperV 7 q7c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link13_lowerV_upperS : lowerV 7 q7c14 < upperS 7 q7c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link13_lowerS_upperV : lowerS 7 q7c14 < upperV 7 q7c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link13_lowerS_upperS : lowerS 7 q7c14 < upperS 7 q7c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link14_lowerV_upperV : lowerV 7 q7c15 < upperV 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link14_lowerV_upperS : lowerV 7 q7c15 < upperS 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link14_lowerS_upperV : lowerS 7 q7c15 < upperV 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link14_lowerS_upperS : lowerS 7 q7c15 < upperS 7 q7c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link15_lowerV_upperV : lowerV 7 q7c16 < upperV 7 q7c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link15_lowerV_upperS : lowerV 7 q7c16 < upperS 7 q7c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link15_lowerS_upperV : lowerS 7 q7c16 < upperV 7 q7c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link15_lowerS_upperS : lowerS 7 q7c16 < upperS 7 q7c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link16_lowerV_upperV : lowerV 7 q7c17 < upperV 7 q7c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link16_lowerV_upperS : lowerV 7 q7c17 < upperS 7 q7c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link16_lowerS_upperV : lowerS 7 q7c17 < upperV 7 q7c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link16_lowerS_upperS : lowerS 7 q7c17 < upperS 7 q7c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link17_lowerV_upperV : lowerV 7 q7c18 < upperV 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link17_lowerV_upperS : lowerV 7 q7c18 < upperS 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link17_lowerS_upperV : lowerS 7 q7c18 < upperV 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_link17_lowerS_upperS : lowerS 7 q7c18 < upperS 7 q7c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_return_domain_upperV : (-2/3:ℝ)<upperV 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

theorem q7_return_domain_upperS : (-2/3:ℝ)<upperS 7 q7c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]

end ArithmeticTopology.LowQGuards
#print axioms ArithmeticTopology.LowQGuards.q7_link0_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link0_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link0_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link0_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link1_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link1_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link1_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link1_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link2_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link2_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link2_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link2_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link3_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link3_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link3_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link3_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link4_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link4_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link4_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link4_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link5_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link5_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link5_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link5_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link6_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link6_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link6_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link6_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link7_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link7_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link7_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link7_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link8_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link8_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link8_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link8_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link9_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link9_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link9_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link9_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link10_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link10_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link10_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link10_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link11_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link11_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link11_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link11_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link12_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link12_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link12_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link12_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link13_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link13_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link13_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link13_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link14_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link14_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link14_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link14_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link15_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link15_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link15_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link15_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link16_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link16_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link16_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link16_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link17_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link17_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_link17_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_link17_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q7_return_domain_upperV
#print axioms ArithmeticTopology.LowQGuards.q7_return_domain_upperS
