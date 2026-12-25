import ArithmeticTopology.ExactCertificateDepths
noncomputable section
namespace ArithmeticTopology.FineCertificateDepths
open Set BoundedEscapeChecker FiniteEscapeDepths ConcreteSeparatorDepths FiniteArcInventory CorePrefixExclusion
open ExactCertificateDepths (HasDepth)

theorem SmallSeparatorProper12_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc0 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc0 t) :
    ∃N≤5,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc0 SmallSeparatorProper12.cells0
    SmallSeparatorProper12.arc0_chain SmallSeparatorProper12.arc0_checks SmallSeparatorProper12_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc1 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc1 t) :
    ∃N≤5,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc1 SmallSeparatorProper12.cells1
    SmallSeparatorProper12.arc1_chain SmallSeparatorProper12.arc1_checks SmallSeparatorProper12_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc2 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc2 t) :
    ∃N≤5,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc2 SmallSeparatorProper12.cells2
    SmallSeparatorProper12.arc2_chain SmallSeparatorProper12.arc2_checks SmallSeparatorProper12_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_depth : HasDepth 11 5 SmallSeparatorProper12_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorProper12_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorProper12_arc0_escapes ht hx hT
  · exact SmallSeparatorProper12_arc1_escapes ht hx hT
  · exact SmallSeparatorProper12_arc2_escapes ht hx hT

theorem SmallSeparatorS14_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc0 t) (hT:z.im^2=arcT SmallSeparatorS14.arc0 t) :
    ∃N≤5,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc0 SmallSeparatorS14.cells0
    SmallSeparatorS14.arc0_chain SmallSeparatorS14.arc0_checks SmallSeparatorS14_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc1 t) (hT:z.im^2=arcT SmallSeparatorS14.arc1 t) :
    ∃N≤5,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc1 SmallSeparatorS14.cells1
    SmallSeparatorS14.arc1_chain SmallSeparatorS14.arc1_checks SmallSeparatorS14_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc2 t) (hT:z.im^2=arcT SmallSeparatorS14.arc2 t) :
    ∃N≤5,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc2 SmallSeparatorS14.cells2
    SmallSeparatorS14.arc2_chain SmallSeparatorS14.arc2_checks SmallSeparatorS14_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_depth : HasDepth 13 5 SmallSeparatorS14_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS14_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS14_arc0_escapes ht hx hT
  · exact SmallSeparatorS14_arc1_escapes ht hx hT
  · exact SmallSeparatorS14_arc2_escapes ht hx hT

theorem SmallSeparatorS15_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc0 t) (hT:z.im^2=arcT SmallSeparatorS15.arc0 t) :
    ∃N≤5,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc0 SmallSeparatorS15.cells0
    SmallSeparatorS15.arc0_chain SmallSeparatorS15.arc0_checks SmallSeparatorS15_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc1 t) (hT:z.im^2=arcT SmallSeparatorS15.arc1 t) :
    ∃N≤5,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc1 SmallSeparatorS15.cells1
    SmallSeparatorS15.arc1_chain SmallSeparatorS15.arc1_checks SmallSeparatorS15_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc2 t) (hT:z.im^2=arcT SmallSeparatorS15.arc2 t) :
    ∃N≤5,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc2 SmallSeparatorS15.cells2
    SmallSeparatorS15.arc2_chain SmallSeparatorS15.arc2_checks SmallSeparatorS15_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_depth : HasDepth 14 5 SmallSeparatorS15_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS15_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS15_arc0_escapes ht hx hT
  · exact SmallSeparatorS15_arc1_escapes ht hx hT
  · exact SmallSeparatorS15_arc2_escapes ht hx hT

theorem SmallSeparatorS16_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc0 t) (hT:z.im^2=arcT SmallSeparatorS16.arc0 t) :
    ∃N≤5,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc0 SmallSeparatorS16.cells0
    SmallSeparatorS16.arc0_chain SmallSeparatorS16.arc0_checks SmallSeparatorS16_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc1 t) (hT:z.im^2=arcT SmallSeparatorS16.arc1 t) :
    ∃N≤5,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc1 SmallSeparatorS16.cells1
    SmallSeparatorS16.arc1_chain SmallSeparatorS16.arc1_checks SmallSeparatorS16_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc2 t) (hT:z.im^2=arcT SmallSeparatorS16.arc2 t) :
    ∃N≤5,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc2 SmallSeparatorS16.cells2
    SmallSeparatorS16.arc2_chain SmallSeparatorS16.arc2_checks SmallSeparatorS16_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_depth : HasDepth 15 5 SmallSeparatorS16_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS16_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS16_arc0_escapes ht hx hT
  · exact SmallSeparatorS16_arc1_escapes ht hx hT
  · exact SmallSeparatorS16_arc2_escapes ht hx hT

theorem SmallSeparatorS17_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc0 t) (hT:z.im^2=arcT SmallSeparatorS17.arc0 t) :
    ∃N≤5,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc0 SmallSeparatorS17.cells0
    SmallSeparatorS17.arc0_chain SmallSeparatorS17.arc0_checks SmallSeparatorS17_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc1 t) (hT:z.im^2=arcT SmallSeparatorS17.arc1 t) :
    ∃N≤5,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc1 SmallSeparatorS17.cells1
    SmallSeparatorS17.arc1_chain SmallSeparatorS17.arc1_checks SmallSeparatorS17_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc2 t) (hT:z.im^2=arcT SmallSeparatorS17.arc2 t) :
    ∃N≤5,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc2 SmallSeparatorS17.cells2
    SmallSeparatorS17.arc2_chain SmallSeparatorS17.arc2_checks SmallSeparatorS17_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_depth : HasDepth 16 5 SmallSeparatorS17_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS17_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS17_arc0_escapes ht hx hT
  · exact SmallSeparatorS17_arc1_escapes ht hx hT
  · exact SmallSeparatorS17_arc2_escapes ht hx hT

end ArithmeticTopology.FineCertificateDepths
#print axioms ArithmeticTopology.FineCertificateDepths.SmallSeparatorProper12_depth
#print axioms ArithmeticTopology.FineCertificateDepths.SmallSeparatorS15_depth
