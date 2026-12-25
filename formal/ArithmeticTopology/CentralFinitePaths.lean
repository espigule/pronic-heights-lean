import ArithmeticTopology.CentralGuardCells

noncomputable section
namespace ArithmeticTopology.CentralFinitePaths
open CentralGuardCells
def right0 (q:ℝ) (m:ℕ) : ℕ→PronicFixedCells.Cell
  | 0 => r0c0 q m
  | 1 => r0c1 q m
  | 2 => r0c2 q m
  | 3 => r0c3 q m
  | 4 => r0c4 q m
  | _ => r0c5 q m
def right1 (q:ℝ) (m:ℕ) : ℕ→PronicFixedCells.Cell
  | 0 => r1c0 q m
  | 1 => r1c1 q m
  | 2 => r1c2 q m
  | 3 => r1c3 q m
  | 4 => r1c4 q m
  | _ => r1c5 q m
def right2 (q:ℝ) (m:ℕ) : ℕ→PronicFixedCells.Cell
  | 0 => r2c0 q m
  | 1 => r2c1 q m
  | 2 => r2c2 q m
  | 3 => r2c3 q m
  | 4 => r2c4 q m
  | 5 => r2c5 q m
  | _ => r2c6 q m
def right3 (q:ℝ) (m:ℕ) : ℕ→PronicFixedCells.Cell
  | 0 => r3c0 q m
  | 1 => r3c1 q m
  | 2 => r3c2 q m
  | 3 => r3c3 q m
  | 4 => r3c4 q m
  | 5 => r3c5 q m
  | 6 => r3c6 q m
  | 7 => r3c7 q m
  | _ => r3c8 q m
end ArithmeticTopology.CentralFinitePaths
