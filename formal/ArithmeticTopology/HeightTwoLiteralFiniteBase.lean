import ArithmeticTopology.HeightTwoStrictEntryChecker
import ArithmeticTopology.HeightTwoPhaseScale

namespace ArithmeticTopology.HeightTwoLiteralFinite
open IntegerTraceChecker HeightTwoPhaseDynamics HeightTwoPhaseScale

def shapeCheck (m : ℕ) (allowed : List (List ℤ)) (cells : List Cell) : Bool :=
  cells.all (fun c => allowed.any (fun ds => decide (c.word = entryWord m++ds)))

noncomputable section
open HeightTwoDiamondTransfer

theorem checked_assigned_entry (m : ℕ) (allowed : List (List ℤ)) (cells : List Cell)
    (a b : ℚ) (hab : a < b)
    (hchain : BernsteinCertificate.intervalChainCheck a b (cells.map (fun c => (left c,right c)))=true)
    (hc : cells.all HeightTwoStrictEntryChecker.check=true)
    (hs : shapeCheck m allowed cells=true) {x : ℝ} (hl : (a:ℝ)≤x) (hu : x≤(b:ℝ)) :
    ∃ ds ∈ allowed, HeightTwoDiamond.Admissible (entryWord m++ds) ∧
      diamondSize (CentralWords.run x (CentralWords.run x (1,1) (entryWord m)) ds)<1 := by
  obtain ⟨p,hp,hpl,hpu⟩ := BernsteinCertificate.chain_covers_closed a b hab _ hchain x hl hu
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hp
  have he := HeightTwoStrictEntryChecker.check_sound c ((List.all_eq_true.mp hc) c hcm) hpl hpu
  have hw := (List.all_eq_true.mp hs) c hcm
  obtain ⟨ds,hd,hword⟩ := List.any_eq_true.mp hw
  have heq : c.word=entryWord m++ds := of_decide_eq_true hword
  rw [heq] at he
  exact ⟨ds,hd,he.1,by simpa only [CentralWords.run_append] using he.2⟩

/-- A whole phase band has outward bounds from any positive rational enclosure
of the Tribonacci parameter. No midpoint rounding enters this implication. -/
theorem phase_interval {r x L U : ℝ} (hL : 0<L) (hl : L≤r) (hu : r≤U)
    (m : ℕ) (hp : (9:ℝ)/80≤phase r x m)
    (hq : phase r x m≤(9/80)*r^3) :
    L-(9/80)/L^(3*m)≤x ∧ x≤U-(9/80)/U^(3*m+3) := by
  have hr : 0<r := hL.trans_le hl
  have hlo := HeightTwoErrorBudget.scaled_phase_bound hr m hq
  have hl1 : r-x≤(9/80)/r^(3*m) := (le_div_iff₀ (pow_pos hr _)).mpr hlo
  have hl2 : (9/80:ℝ)/r^(3*m)≤(9/80)/L^(3*m) :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hL _) (pow_le_pow_left₀ hL.le hl _)
  have hu1 : (9/80:ℝ)/r^(3*m+3)≤r-x := (div_le_iff₀ (pow_pos hr _)).mpr hp
  have hu2 : (9/80:ℝ)/U^(3*m+3)≤(9/80)/r^(3*m+3) :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hr _) (pow_le_pow_left₀ hr.le hu _)
  constructor <;> linarith

end
end ArithmeticTopology.HeightTwoLiteralFinite
#print axioms ArithmeticTopology.HeightTwoLiteralFinite.checked_assigned_entry
#print axioms ArithmeticTopology.HeightTwoLiteralFinite.phase_interval
