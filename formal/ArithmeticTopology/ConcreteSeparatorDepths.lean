import ArithmeticTopology.TreeDepthBounds
import ArithmeticTopology.BinarySeparatorArc0
import ArithmeticTopology.BinarySeparatorArc1
import ArithmeticTopology.BinarySeparatorArc2
import ArithmeticTopology.BinarySeparatorArc3
import ArithmeticTopology.BinarySeparatorArc4
import ArithmeticTopology.BinarySeparatorArc5
import ArithmeticTopology.BinarySeparatorArc6
import ArithmeticTopology.BinarySeparatorArc7
import ArithmeticTopology.BinarySeparatorArc8
import ArithmeticTopology.SmallSeparatorBarrier10
import ArithmeticTopology.SmallSeparatorBarrier4
import ArithmeticTopology.SmallSeparatorBarrier5
import ArithmeticTopology.SmallSeparatorBarrier6
import ArithmeticTopology.SmallSeparatorBarrier9
import ArithmeticTopology.SmallSeparatorProper12
import ArithmeticTopology.SmallSeparatorS14
import ArithmeticTopology.SmallSeparatorS15
import ArithmeticTopology.SmallSeparatorS16
import ArithmeticTopology.SmallSeparatorS17

/-! Bounds on every literal finite tree used by the binary and small-height barriers.
The checker reads the actual cells, while structural depth is bounded by their indices. -/
namespace ArithmeticTopology.ConcreteSeparatorDepths
open TreeDepthBounds
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem BinarySeparatorArc0_cells0_indices : indicesCheck 26 BinarySeparatorArc0.cells0 = true := by decide +kernel
theorem BinarySeparatorArc0_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc0.cells0) : depth c.tree ≤ 26 :=
  checked_depths BinarySeparatorArc0_cells0_indices hc

theorem BinarySeparatorArc1_cells0_indices : indicesCheck 35 BinarySeparatorArc1.cells0 = true := by decide +kernel
theorem BinarySeparatorArc1_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc1.cells0) : depth c.tree ≤ 35 :=
  checked_depths BinarySeparatorArc1_cells0_indices hc

theorem BinarySeparatorArc2_cells0_indices : indicesCheck 28 BinarySeparatorArc2.cells0 = true := by decide +kernel
theorem BinarySeparatorArc2_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc2.cells0) : depth c.tree ≤ 28 :=
  checked_depths BinarySeparatorArc2_cells0_indices hc

theorem BinarySeparatorArc3_cells0_indices : indicesCheck 28 BinarySeparatorArc3.cells0 = true := by decide +kernel
theorem BinarySeparatorArc3_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc3.cells0) : depth c.tree ≤ 28 :=
  checked_depths BinarySeparatorArc3_cells0_indices hc

theorem BinarySeparatorArc4_cells0_indices : indicesCheck 27 BinarySeparatorArc4.cells0 = true := by decide +kernel
theorem BinarySeparatorArc4_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc4.cells0) : depth c.tree ≤ 27 :=
  checked_depths BinarySeparatorArc4_cells0_indices hc

theorem BinarySeparatorArc5_cells0_indices : indicesCheck 32 BinarySeparatorArc5.cells0 = true := by decide +kernel
theorem BinarySeparatorArc5_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc5.cells0) : depth c.tree ≤ 32 :=
  checked_depths BinarySeparatorArc5_cells0_indices hc

theorem BinarySeparatorArc6_cells0_indices : indicesCheck 26 BinarySeparatorArc6.cells0 = true := by decide +kernel
theorem BinarySeparatorArc6_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc6.cells0) : depth c.tree ≤ 26 :=
  checked_depths BinarySeparatorArc6_cells0_indices hc

theorem BinarySeparatorArc7_cells0_indices : indicesCheck 29 BinarySeparatorArc7.cells0 = true := by decide +kernel
theorem BinarySeparatorArc7_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc7.cells0) : depth c.tree ≤ 29 :=
  checked_depths BinarySeparatorArc7_cells0_indices hc

theorem BinarySeparatorArc8_cells0_indices : indicesCheck 14 BinarySeparatorArc8.cells0 = true := by decide +kernel
theorem BinarySeparatorArc8_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ BinarySeparatorArc8.cells0) : depth c.tree ≤ 14 :=
  checked_depths BinarySeparatorArc8_cells0_indices hc

theorem SmallSeparatorBarrier10_cells0_indices : indicesCheck 6 SmallSeparatorBarrier10.cells0 = true := by decide +kernel
theorem SmallSeparatorBarrier10_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier10.cells0) : depth c.tree ≤ 6 :=
  checked_depths SmallSeparatorBarrier10_cells0_indices hc

theorem SmallSeparatorBarrier10_cells1_indices : indicesCheck 6 SmallSeparatorBarrier10.cells1 = true := by decide +kernel
theorem SmallSeparatorBarrier10_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier10.cells1) : depth c.tree ≤ 6 :=
  checked_depths SmallSeparatorBarrier10_cells1_indices hc

theorem SmallSeparatorBarrier10_cells2_indices : indicesCheck 6 SmallSeparatorBarrier10.cells2 = true := by decide +kernel
theorem SmallSeparatorBarrier10_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier10.cells2) : depth c.tree ≤ 6 :=
  checked_depths SmallSeparatorBarrier10_cells2_indices hc

theorem SmallSeparatorBarrier4_cells0_indices : indicesCheck 7 SmallSeparatorBarrier4.cells0 = true := by decide +kernel
theorem SmallSeparatorBarrier4_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier4.cells0) : depth c.tree ≤ 7 :=
  checked_depths SmallSeparatorBarrier4_cells0_indices hc

theorem SmallSeparatorBarrier4_cells1_indices : indicesCheck 7 SmallSeparatorBarrier4.cells1 = true := by decide +kernel
theorem SmallSeparatorBarrier4_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier4.cells1) : depth c.tree ≤ 7 :=
  checked_depths SmallSeparatorBarrier4_cells1_indices hc

theorem SmallSeparatorBarrier4_cells2_indices : indicesCheck 7 SmallSeparatorBarrier4.cells2 = true := by decide +kernel
theorem SmallSeparatorBarrier4_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier4.cells2) : depth c.tree ≤ 7 :=
  checked_depths SmallSeparatorBarrier4_cells2_indices hc

theorem SmallSeparatorBarrier5_cells0_indices : indicesCheck 5 SmallSeparatorBarrier5.cells0 = true := by decide +kernel
theorem SmallSeparatorBarrier5_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier5.cells0) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier5_cells0_indices hc

theorem SmallSeparatorBarrier5_cells1_indices : indicesCheck 5 SmallSeparatorBarrier5.cells1 = true := by decide +kernel
theorem SmallSeparatorBarrier5_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier5.cells1) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier5_cells1_indices hc

theorem SmallSeparatorBarrier5_cells2_indices : indicesCheck 5 SmallSeparatorBarrier5.cells2 = true := by decide +kernel
theorem SmallSeparatorBarrier5_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier5.cells2) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier5_cells2_indices hc

theorem SmallSeparatorBarrier6_cells0_indices : indicesCheck 5 SmallSeparatorBarrier6.cells0 = true := by decide +kernel
theorem SmallSeparatorBarrier6_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier6.cells0) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier6_cells0_indices hc

theorem SmallSeparatorBarrier6_cells1_indices : indicesCheck 5 SmallSeparatorBarrier6.cells1 = true := by decide +kernel
theorem SmallSeparatorBarrier6_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier6.cells1) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier6_cells1_indices hc

theorem SmallSeparatorBarrier6_cells2_indices : indicesCheck 5 SmallSeparatorBarrier6.cells2 = true := by decide +kernel
theorem SmallSeparatorBarrier6_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier6.cells2) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorBarrier6_cells2_indices hc

theorem SmallSeparatorBarrier9_cells0_indices : indicesCheck 4 SmallSeparatorBarrier9.cells0 = true := by decide +kernel
theorem SmallSeparatorBarrier9_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier9.cells0) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorBarrier9_cells0_indices hc

theorem SmallSeparatorBarrier9_cells1_indices : indicesCheck 4 SmallSeparatorBarrier9.cells1 = true := by decide +kernel
theorem SmallSeparatorBarrier9_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier9.cells1) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorBarrier9_cells1_indices hc

theorem SmallSeparatorBarrier9_cells2_indices : indicesCheck 4 SmallSeparatorBarrier9.cells2 = true := by decide +kernel
theorem SmallSeparatorBarrier9_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorBarrier9.cells2) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorBarrier9_cells2_indices hc

theorem SmallSeparatorProper12_cells0_indices : indicesCheck 5 SmallSeparatorProper12.cells0 = true := by decide +kernel
theorem SmallSeparatorProper12_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorProper12.cells0) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorProper12_cells0_indices hc

theorem SmallSeparatorProper12_cells1_indices : indicesCheck 5 SmallSeparatorProper12.cells1 = true := by decide +kernel
theorem SmallSeparatorProper12_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorProper12.cells1) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorProper12_cells1_indices hc

theorem SmallSeparatorProper12_cells2_indices : indicesCheck 5 SmallSeparatorProper12.cells2 = true := by decide +kernel
theorem SmallSeparatorProper12_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorProper12.cells2) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorProper12_cells2_indices hc

theorem SmallSeparatorS14_cells0_indices : indicesCheck 4 SmallSeparatorS14.cells0 = true := by decide +kernel
theorem SmallSeparatorS14_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS14.cells0) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS14_cells0_indices hc

theorem SmallSeparatorS14_cells1_indices : indicesCheck 4 SmallSeparatorS14.cells1 = true := by decide +kernel
theorem SmallSeparatorS14_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS14.cells1) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS14_cells1_indices hc

theorem SmallSeparatorS14_cells2_indices : indicesCheck 4 SmallSeparatorS14.cells2 = true := by decide +kernel
theorem SmallSeparatorS14_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS14.cells2) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS14_cells2_indices hc

theorem SmallSeparatorS15_cells0_indices : indicesCheck 5 SmallSeparatorS15.cells0 = true := by decide +kernel
theorem SmallSeparatorS15_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS15.cells0) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS15_cells0_indices hc

theorem SmallSeparatorS15_cells1_indices : indicesCheck 5 SmallSeparatorS15.cells1 = true := by decide +kernel
theorem SmallSeparatorS15_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS15.cells1) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS15_cells1_indices hc

theorem SmallSeparatorS15_cells2_indices : indicesCheck 5 SmallSeparatorS15.cells2 = true := by decide +kernel
theorem SmallSeparatorS15_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS15.cells2) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS15_cells2_indices hc

theorem SmallSeparatorS16_cells0_indices : indicesCheck 4 SmallSeparatorS16.cells0 = true := by decide +kernel
theorem SmallSeparatorS16_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS16.cells0) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS16_cells0_indices hc

theorem SmallSeparatorS16_cells1_indices : indicesCheck 4 SmallSeparatorS16.cells1 = true := by decide +kernel
theorem SmallSeparatorS16_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS16.cells1) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS16_cells1_indices hc

theorem SmallSeparatorS16_cells2_indices : indicesCheck 4 SmallSeparatorS16.cells2 = true := by decide +kernel
theorem SmallSeparatorS16_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS16.cells2) : depth c.tree ≤ 4 :=
  checked_depths SmallSeparatorS16_cells2_indices hc

theorem SmallSeparatorS17_cells0_indices : indicesCheck 5 SmallSeparatorS17.cells0 = true := by decide +kernel
theorem SmallSeparatorS17_cells0_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS17.cells0) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS17_cells0_indices hc

theorem SmallSeparatorS17_cells1_indices : indicesCheck 5 SmallSeparatorS17.cells1 = true := by decide +kernel
theorem SmallSeparatorS17_cells1_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS17.cells1) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS17_cells1_indices hc

theorem SmallSeparatorS17_cells2_indices : indicesCheck 5 SmallSeparatorS17.cells2 = true := by decide +kernel
theorem SmallSeparatorS17_cells2_depth {c : DeepEscapeChecker.Cell}
    (hc : c ∈ SmallSeparatorS17.cells2) : depth c.tree ≤ 5 :=
  checked_depths SmallSeparatorS17_cells2_indices hc

end ArithmeticTopology.ConcreteSeparatorDepths
