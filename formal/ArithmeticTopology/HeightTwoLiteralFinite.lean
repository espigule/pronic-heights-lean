import ArithmeticTopology.HeightTwoLiteralFinite00
import ArithmeticTopology.HeightTwoLiteralFinite01
import ArithmeticTopology.HeightTwoLiteralFinite02
import ArithmeticTopology.HeightTwoLiteralFinite03
import ArithmeticTopology.HeightTwoLiteralFinite04
import ArithmeticTopology.HeightTwoLiteralFinite05
import ArithmeticTopology.HeightTwoLiteralFinite06
import ArithmeticTopology.HeightTwoLiteralFinite07
import ArithmeticTopology.HeightTwoLiteralFinite08
import ArithmeticTopology.HeightTwoDiamondTopology

namespace ArithmeticTopology.HeightTwoLiteralFinite
open HeightTwoPhaseDynamics HeightTwoPhaseScale HeightTwoDiamondTransfer

def allowed : ℕ → List (List ℤ)
  | 0 => HeightTwoLiteralFinite00.allowed
  | 1 => HeightTwoLiteralFinite01.allowed
  | 2 => HeightTwoLiteralFinite02.allowed
  | 3 => HeightTwoLiteralFinite03.allowed
  | 4 => HeightTwoLiteralFinite04.allowed
  | 5 => HeightTwoLiteralFinite05.allowed
  | 6 => HeightTwoLiteralFinite06.allowed
  | 7 => HeightTwoLiteralFinite07.allowed
  | 8 => HeightTwoLiteralFinite08.allowed
  | _ => []

noncomputable section

theorem small_scales {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r)
    (hu : r≤((1839286755214162/1000000000000000:ℚ):ℝ)) {m : ℕ} (hm : m≤8)
    (hp : (9:ℝ)/80≤phase r x m) (hq : phase r x m≤(9/80)*r^3) :
    ∃ds∈allowed m, HeightTwoDiamond.Admissible (entryWord m++ds) ∧
      diamondSize (CentralWords.run x (CentralWords.run x (1,1) (entryWord m)) ds)<1 := by
  have he : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact HeightTwoLiteralFinite00.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite01.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite02.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite03.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite04.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite05.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite06.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite07.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq
  · exact HeightTwoLiteralFinite08.assigned_entry hl (by norm_num at hu ⊢; exact hu) hp hq

theorem small_scales_phase {r τ : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r)
    (hu : r≤((1839286755214162/1000000000000000:ℚ):ℝ)) {m : ℕ} (hm : m≤8)
    (hp : (9:ℝ)/80≤τ) (hq : τ≤(9/80)*r^3) :
    ∃ds∈allowed m, HeightTwoDiamond.Admissible (entryWord m++ds) ∧
      CentralWords.run (r-τ/r^(3*m+3))
        (CentralWords.run (r-τ/r^(3*m+3)) (1,1) (entryWord m)) ds ∈
          interior {s : ℝ×ℝ | HeightTwoDiamond.diamond s} := by
  have hr : r ≠ 0 := ne_of_gt (by norm_num at hl; linarith)
  have he : phase r (r-τ/r^(3*m+3)) m=τ := by
    dsimp [phase]
    field_simp
  obtain ⟨ds,hd,ha,hs⟩ := small_scales hl hu hm (by rw [he]; exact hp) (by rw [he]; exact hq)
  exact ⟨ds,hd,ha,HeightTwoDiamondTopology.strict_size_interior hs⟩

end
end ArithmeticTopology.HeightTwoLiteralFinite
#print axioms ArithmeticTopology.HeightTwoLiteralFinite.small_scales
#print axioms ArithmeticTopology.HeightTwoLiteralFinite.small_scales_phase
