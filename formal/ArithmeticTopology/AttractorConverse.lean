import ArithmeticTopology.ActualAttractor

/-!
# The compact separation step in the attractor converse

Connectedness of the actual attractor forces its first affine piece to meet
another piece. The passage from an arbitrary piece intersection to an
adjacent intersection is a separate planar crossing assertion.
-/
noncomputable section
open Set Metric
namespace ArithmeticTopology.ActualAttractor

/-- In a connected actual attractor, the first affine piece meets a distinct
piece. Compactness and the complete finite cover are derived from addresses. -/
theorem connected_attractor_first_piece_intersection {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hc : IsConnected (attractor h z)) :
    ∃ i : Fin h, ∃ x ∈ attractor h z, ∃ y ∈ attractor h z,
      piece h z 0 x = piece h z i.succ y := by
  let A : Set ℂ := piece h z 0 '' attractor h z
  let B : Set ℂ := ⋃ i : Fin h, piece h z i.succ '' attractor h z
  have hcont (i : Fin (h + 1)) : Continuous (piece h z i) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hA : IsClosed A := ((attractor_isCompact hz).image (hcont 0)).isClosed
  have hB : IsClosed B :=
    (isCompact_iUnion (fun i : Fin h => (attractor_isCompact hz).image (hcont i.succ))).isClosed
  have hcover : attractor h z ⊆ A ∪ B := by
    intro w hw
    obtain ⟨i, y, hy, rfl⟩ := attractor_self_cover hz hw
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨y, hy, rfl⟩⟩)
  obtain ⟨w, hw⟩ := attractor_nonempty h z
  have hmeetA : (attractor h z ∩ A).Nonempty :=
    ⟨piece h z 0 w, piece_mem_attractor hz 0 hw, ⟨w, hw, rfl⟩⟩
  let j : Fin h := ⟨0, by omega⟩
  have hmeetB : (attractor h z ∩ B).Nonempty :=
    ⟨piece h z j.succ w, piece_mem_attractor hz j.succ hw,
      Set.mem_iUnion.mpr ⟨j, ⟨w, hw, rfl⟩⟩⟩
  obtain ⟨v, _, hvA, hvB⟩ :=
    isPreconnected_closed_iff.mp hc.isPreconnected A B hA hB hcover hmeetA hmeetB
  obtain ⟨x, hx, hxv⟩ := hvA
  obtain ⟨i, y, hy, hyv⟩ := Set.mem_iUnion.mp hvB
  exact ⟨i, x, hx, y, hy, hxv.trans hyv.symm⟩

end ArithmeticTopology.ActualAttractor

#print axioms ArithmeticTopology.ActualAttractor.connected_attractor_first_piece_intersection
