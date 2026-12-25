import ArithmeticTopology.DeepEscapeChecker

/-! Structural depth of the actual indexed exclusion trees. -/
namespace ArithmeticTopology.TreeDepthBounds
open BoundedEscapeChecker

/-- Maximum number of branches along a path. -/
def depth : {N : ℕ} → Tree N → ℕ
  | _, .leaf _ => 0
  | _ + 1, .branch _ _ children => (Finset.univ.sup fun i => depth (children i)) + 1

/-- The type index is an upper bound, even when a leaf has a padded index. -/
theorem depth_le_index {N : ℕ} (tree : Tree N) : depth tree ≤ N := by
  induction tree with
  | leaf => simp [depth]
  | branch lo count children ih =>
      simp only [depth]
      exact Nat.add_le_add_right (Finset.sup_le fun i _ => ih i) 1

theorem bounded_cell_depth (cell : BoundedEscapeChecker.Cell) : depth cell.tree ≤ 6 :=
  depth_le_index cell.tree

/-- A finite test of the declared indices is enough to bound every actual tree. -/
def indicesCheck (bound : ℕ) (cells : List DeepEscapeChecker.Cell) : Bool :=
  cells.all (fun cell => decide (cell.depth ≤ bound))

theorem checked_depths {bound : ℕ} {cells : List DeepEscapeChecker.Cell}
    (h : indicesCheck bound cells = true) {cell : DeepEscapeChecker.Cell}
    (hc : cell ∈ cells) : depth cell.tree ≤ bound := by
  exact (depth_le_index cell.tree).trans
    (of_decide_eq_true (List.all_eq_true.mp h cell hc))

#print axioms depth_le_index
#print axioms bounded_cell_depth
#print axioms checked_depths
end ArithmeticTopology.TreeDepthBounds
