import ArithmeticTopology.FiniteEscapeDepths
import ArithmeticTopology.FiniteArcInventory

noncomputable section
namespace ArithmeticTopology.ExactCertificateDepths
open Set BoundedEscapeChecker FiniteEscapeDepths ConcreteSeparatorDepths FiniteArcInventory CorePrefixExclusion

def HasDepth (h bound : ℕ) (arcs : List Arc) : Prop :=
  ∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t →
    ∃N≤bound,1<z.re ∧ Escapes h z N (2*z.re,1)

theorem BinarySeparatorArc0_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc0.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc0.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc0.arc0 BinarySeparatorArc0.cells0
    BinarySeparatorArc0.arc0_chain BinarySeparatorArc0.arc0_checks BinarySeparatorArc0_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc0_depth : HasDepth 1 35 BinarySeparatorArc0_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc0_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc0_arc0_escapes ht hx hT

theorem BinarySeparatorArc1_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc1.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc1.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc1.arc0 BinarySeparatorArc1.cells0
    BinarySeparatorArc1.arc0_chain BinarySeparatorArc1.arc0_checks BinarySeparatorArc1_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc1_depth : HasDepth 1 35 BinarySeparatorArc1_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc1_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc1_arc0_escapes ht hx hT

theorem BinarySeparatorArc2_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc2.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc2.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc2.arc0 BinarySeparatorArc2.cells0
    BinarySeparatorArc2.arc0_chain BinarySeparatorArc2.arc0_checks BinarySeparatorArc2_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc2_depth : HasDepth 1 35 BinarySeparatorArc2_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc2_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc2_arc0_escapes ht hx hT

theorem BinarySeparatorArc3_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc3.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc3.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc3.arc0 BinarySeparatorArc3.cells0
    BinarySeparatorArc3.arc0_chain BinarySeparatorArc3.arc0_checks BinarySeparatorArc3_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc3_depth : HasDepth 1 35 BinarySeparatorArc3_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc3_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc3_arc0_escapes ht hx hT

theorem BinarySeparatorArc4_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc4.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc4.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc4.arc0 BinarySeparatorArc4.cells0
    BinarySeparatorArc4.arc0_chain BinarySeparatorArc4.arc0_checks BinarySeparatorArc4_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc4_depth : HasDepth 1 35 BinarySeparatorArc4_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc4_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc4_arc0_escapes ht hx hT

theorem BinarySeparatorArc5_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc5.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc5.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc5.arc0 BinarySeparatorArc5.cells0
    BinarySeparatorArc5.arc0_chain BinarySeparatorArc5.arc0_checks BinarySeparatorArc5_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc5_depth : HasDepth 1 35 BinarySeparatorArc5_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc5_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc5_arc0_escapes ht hx hT

theorem BinarySeparatorArc6_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc6.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc6.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc6.arc0 BinarySeparatorArc6.cells0
    BinarySeparatorArc6.arc0_chain BinarySeparatorArc6.arc0_checks BinarySeparatorArc6_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc6_depth : HasDepth 1 35 BinarySeparatorArc6_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc6_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc6_arc0_escapes ht hx hT

theorem BinarySeparatorArc7_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc7.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc7.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc7.arc0 BinarySeparatorArc7.cells0
    BinarySeparatorArc7.arc0_chain BinarySeparatorArc7.arc0_checks BinarySeparatorArc7_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc7_depth : HasDepth 1 35 BinarySeparatorArc7_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc7_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc7_arc0_escapes ht hx hT

theorem BinarySeparatorArc8_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BinarySeparatorArc8.arc0 t) (hT:z.im^2=arcT BinarySeparatorArc8.arc0 t) :
    ∃N≤35,1<z.re ∧ Escapes 1 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes BinarySeparatorArc8.arc0 BinarySeparatorArc8.cells0
    BinarySeparatorArc8.arc0_chain BinarySeparatorArc8.arc0_checks BinarySeparatorArc8_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem BinarySeparatorArc8_depth : HasDepth 1 35 BinarySeparatorArc8_arcs := by
  intro arc ha t ht z hx hT
  simp only [BinarySeparatorArc8_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc8_arc0_escapes ht hx hT

theorem SmallSeparatorBarrier10_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier10.arc0 t) (hT:z.im^2=arcT SmallSeparatorBarrier10.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 9 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier10.arc0 SmallSeparatorBarrier10.cells0
    SmallSeparatorBarrier10.arc0_chain SmallSeparatorBarrier10.arc0_checks SmallSeparatorBarrier10_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier10_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier10.arc1 t) (hT:z.im^2=arcT SmallSeparatorBarrier10.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 9 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier10.arc1 SmallSeparatorBarrier10.cells1
    SmallSeparatorBarrier10.arc1_chain SmallSeparatorBarrier10.arc1_checks SmallSeparatorBarrier10_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier10_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier10.arc2 t) (hT:z.im^2=arcT SmallSeparatorBarrier10.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 9 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier10.arc2 SmallSeparatorBarrier10.cells2
    SmallSeparatorBarrier10.arc2_chain SmallSeparatorBarrier10.arc2_checks SmallSeparatorBarrier10_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier10_depth : HasDepth 9 6 SmallSeparatorBarrier10_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorBarrier10_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorBarrier10_arc0_escapes ht hx hT
  · exact SmallSeparatorBarrier10_arc1_escapes ht hx hT
  · exact SmallSeparatorBarrier10_arc2_escapes ht hx hT

theorem SmallSeparatorBarrier4_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier4.arc0 t) (hT:z.im^2=arcT SmallSeparatorBarrier4.arc0 t) :
    ∃N≤7,1<z.re ∧ Escapes 3 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier4.arc0 SmallSeparatorBarrier4.cells0
    SmallSeparatorBarrier4.arc0_chain SmallSeparatorBarrier4.arc0_checks SmallSeparatorBarrier4_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier4_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier4.arc1 t) (hT:z.im^2=arcT SmallSeparatorBarrier4.arc1 t) :
    ∃N≤7,1<z.re ∧ Escapes 3 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier4.arc1 SmallSeparatorBarrier4.cells1
    SmallSeparatorBarrier4.arc1_chain SmallSeparatorBarrier4.arc1_checks SmallSeparatorBarrier4_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier4_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier4.arc2 t) (hT:z.im^2=arcT SmallSeparatorBarrier4.arc2 t) :
    ∃N≤7,1<z.re ∧ Escapes 3 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier4.arc2 SmallSeparatorBarrier4.cells2
    SmallSeparatorBarrier4.arc2_chain SmallSeparatorBarrier4.arc2_checks SmallSeparatorBarrier4_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier4_depth : HasDepth 3 7 SmallSeparatorBarrier4_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorBarrier4_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorBarrier4_arc0_escapes ht hx hT
  · exact SmallSeparatorBarrier4_arc1_escapes ht hx hT
  · exact SmallSeparatorBarrier4_arc2_escapes ht hx hT

theorem SmallSeparatorBarrier5_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier5.arc0 t) (hT:z.im^2=arcT SmallSeparatorBarrier5.arc0 t) :
    ∃N≤7,1<z.re ∧ Escapes 4 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier5.arc0 SmallSeparatorBarrier5.cells0
    SmallSeparatorBarrier5.arc0_chain SmallSeparatorBarrier5.arc0_checks SmallSeparatorBarrier5_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier5_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier5.arc1 t) (hT:z.im^2=arcT SmallSeparatorBarrier5.arc1 t) :
    ∃N≤7,1<z.re ∧ Escapes 4 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier5.arc1 SmallSeparatorBarrier5.cells1
    SmallSeparatorBarrier5.arc1_chain SmallSeparatorBarrier5.arc1_checks SmallSeparatorBarrier5_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier5_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier5.arc2 t) (hT:z.im^2=arcT SmallSeparatorBarrier5.arc2 t) :
    ∃N≤7,1<z.re ∧ Escapes 4 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier5.arc2 SmallSeparatorBarrier5.cells2
    SmallSeparatorBarrier5.arc2_chain SmallSeparatorBarrier5.arc2_checks SmallSeparatorBarrier5_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier5_depth : HasDepth 4 7 SmallSeparatorBarrier5_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorBarrier5_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorBarrier5_arc0_escapes ht hx hT
  · exact SmallSeparatorBarrier5_arc1_escapes ht hx hT
  · exact SmallSeparatorBarrier5_arc2_escapes ht hx hT

theorem SmallSeparatorBarrier6_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier6.arc0 t) (hT:z.im^2=arcT SmallSeparatorBarrier6.arc0 t) :
    ∃N≤7,1<z.re ∧ Escapes 5 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier6.arc0 SmallSeparatorBarrier6.cells0
    SmallSeparatorBarrier6.arc0_chain SmallSeparatorBarrier6.arc0_checks SmallSeparatorBarrier6_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier6_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier6.arc1 t) (hT:z.im^2=arcT SmallSeparatorBarrier6.arc1 t) :
    ∃N≤7,1<z.re ∧ Escapes 5 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier6.arc1 SmallSeparatorBarrier6.cells1
    SmallSeparatorBarrier6.arc1_chain SmallSeparatorBarrier6.arc1_checks SmallSeparatorBarrier6_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier6_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier6.arc2 t) (hT:z.im^2=arcT SmallSeparatorBarrier6.arc2 t) :
    ∃N≤7,1<z.re ∧ Escapes 5 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier6.arc2 SmallSeparatorBarrier6.cells2
    SmallSeparatorBarrier6.arc2_chain SmallSeparatorBarrier6.arc2_checks SmallSeparatorBarrier6_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier6_depth : HasDepth 5 7 SmallSeparatorBarrier6_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorBarrier6_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorBarrier6_arc0_escapes ht hx hT
  · exact SmallSeparatorBarrier6_arc1_escapes ht hx hT
  · exact SmallSeparatorBarrier6_arc2_escapes ht hx hT

theorem SmallSeparatorBarrier9_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier9.arc0 t) (hT:z.im^2=arcT SmallSeparatorBarrier9.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 8 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier9.arc0 SmallSeparatorBarrier9.cells0
    SmallSeparatorBarrier9.arc0_chain SmallSeparatorBarrier9.arc0_checks SmallSeparatorBarrier9_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier9_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier9.arc1 t) (hT:z.im^2=arcT SmallSeparatorBarrier9.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 8 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier9.arc1 SmallSeparatorBarrier9.cells1
    SmallSeparatorBarrier9.arc1_chain SmallSeparatorBarrier9.arc1_checks SmallSeparatorBarrier9_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier9_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorBarrier9.arc2 t) (hT:z.im^2=arcT SmallSeparatorBarrier9.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 8 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorBarrier9.arc2 SmallSeparatorBarrier9.cells2
    SmallSeparatorBarrier9.arc2_chain SmallSeparatorBarrier9.arc2_checks SmallSeparatorBarrier9_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorBarrier9_depth : HasDepth 8 6 SmallSeparatorBarrier9_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorBarrier9_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorBarrier9_arc0_escapes ht hx hT
  · exact SmallSeparatorBarrier9_arc1_escapes ht hx hT
  · exact SmallSeparatorBarrier9_arc2_escapes ht hx hT

theorem SmallSeparatorProper12_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc0 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc0 SmallSeparatorProper12.cells0
    SmallSeparatorProper12.arc0_chain SmallSeparatorProper12.arc0_checks SmallSeparatorProper12_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc1 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc1 SmallSeparatorProper12.cells1
    SmallSeparatorProper12.arc1_chain SmallSeparatorProper12.arc1_checks SmallSeparatorProper12_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorProper12.arc2 t) (hT:z.im^2=arcT SmallSeparatorProper12.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 11 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorProper12.arc2 SmallSeparatorProper12.cells2
    SmallSeparatorProper12.arc2_chain SmallSeparatorProper12.arc2_checks SmallSeparatorProper12_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorProper12_depth : HasDepth 11 6 SmallSeparatorProper12_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorProper12_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorProper12_arc0_escapes ht hx hT
  · exact SmallSeparatorProper12_arc1_escapes ht hx hT
  · exact SmallSeparatorProper12_arc2_escapes ht hx hT

theorem SmallSeparatorS14_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc0 t) (hT:z.im^2=arcT SmallSeparatorS14.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc0 SmallSeparatorS14.cells0
    SmallSeparatorS14.arc0_chain SmallSeparatorS14.arc0_checks SmallSeparatorS14_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc1 t) (hT:z.im^2=arcT SmallSeparatorS14.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc1 SmallSeparatorS14.cells1
    SmallSeparatorS14.arc1_chain SmallSeparatorS14.arc1_checks SmallSeparatorS14_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS14.arc2 t) (hT:z.im^2=arcT SmallSeparatorS14.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 13 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS14.arc2 SmallSeparatorS14.cells2
    SmallSeparatorS14.arc2_chain SmallSeparatorS14.arc2_checks SmallSeparatorS14_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS14_depth : HasDepth 13 6 SmallSeparatorS14_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS14_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS14_arc0_escapes ht hx hT
  · exact SmallSeparatorS14_arc1_escapes ht hx hT
  · exact SmallSeparatorS14_arc2_escapes ht hx hT

theorem SmallSeparatorS15_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc0 t) (hT:z.im^2=arcT SmallSeparatorS15.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc0 SmallSeparatorS15.cells0
    SmallSeparatorS15.arc0_chain SmallSeparatorS15.arc0_checks SmallSeparatorS15_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc1 t) (hT:z.im^2=arcT SmallSeparatorS15.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc1 SmallSeparatorS15.cells1
    SmallSeparatorS15.arc1_chain SmallSeparatorS15.arc1_checks SmallSeparatorS15_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS15.arc2 t) (hT:z.im^2=arcT SmallSeparatorS15.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 14 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS15.arc2 SmallSeparatorS15.cells2
    SmallSeparatorS15.arc2_chain SmallSeparatorS15.arc2_checks SmallSeparatorS15_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS15_depth : HasDepth 14 6 SmallSeparatorS15_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS15_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS15_arc0_escapes ht hx hT
  · exact SmallSeparatorS15_arc1_escapes ht hx hT
  · exact SmallSeparatorS15_arc2_escapes ht hx hT

theorem SmallSeparatorS16_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc0 t) (hT:z.im^2=arcT SmallSeparatorS16.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc0 SmallSeparatorS16.cells0
    SmallSeparatorS16.arc0_chain SmallSeparatorS16.arc0_checks SmallSeparatorS16_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc1 t) (hT:z.im^2=arcT SmallSeparatorS16.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc1 SmallSeparatorS16.cells1
    SmallSeparatorS16.arc1_chain SmallSeparatorS16.arc1_checks SmallSeparatorS16_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS16.arc2 t) (hT:z.im^2=arcT SmallSeparatorS16.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 15 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS16.arc2 SmallSeparatorS16.cells2
    SmallSeparatorS16.arc2_chain SmallSeparatorS16.arc2_checks SmallSeparatorS16_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS16_depth : HasDepth 15 6 SmallSeparatorS16_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS16_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS16_arc0_escapes ht hx hT
  · exact SmallSeparatorS16_arc1_escapes ht hx hT
  · exact SmallSeparatorS16_arc2_escapes ht hx hT

theorem SmallSeparatorS17_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc0 t) (hT:z.im^2=arcT SmallSeparatorS17.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc0 SmallSeparatorS17.cells0
    SmallSeparatorS17.arc0_chain SmallSeparatorS17.arc0_checks SmallSeparatorS17_cells0_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc1 t) (hT:z.im^2=arcT SmallSeparatorS17.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc1 SmallSeparatorS17.cells1
    SmallSeparatorS17.arc1_chain SmallSeparatorS17.arc1_checks SmallSeparatorS17_cells1_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX SmallSeparatorS17.arc2 t) (hT:z.im^2=arcT SmallSeparatorS17.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 16 z N (2*z.re,1) := by
  obtain ⟨N,hN,he⟩ := checked_arc_escapes SmallSeparatorS17.arc2 SmallSeparatorS17.cells2
    SmallSeparatorS17.arc2_chain SmallSeparatorS17.arc2_checks SmallSeparatorS17_cells2_indices ht hx hT
  exact ⟨N,hN.trans (by norm_num),he⟩

theorem SmallSeparatorS17_depth : HasDepth 16 6 SmallSeparatorS17_arcs := by
  intro arc ha t ht z hx hT
  simp only [SmallSeparatorS17_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact SmallSeparatorS17_arc0_escapes ht hx hT
  · exact SmallSeparatorS17_arc1_escapes ht hx hT
  · exact SmallSeparatorS17_arc2_escapes ht hx hT

theorem BoundedSeparatorB01_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB01.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB01.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 23 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB01.arc0 BoundedSeparatorB01.cells0 BoundedSeparatorB01.arc0_chain BoundedSeparatorB01.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB01_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB01.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB01.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 23 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB01.arc1 BoundedSeparatorB01.cells1 BoundedSeparatorB01.arc1_chain BoundedSeparatorB01.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB01_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB01.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB01.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 23 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB01.arc2 BoundedSeparatorB01.cells2 BoundedSeparatorB01.arc2_chain BoundedSeparatorB01.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB01_depth : HasDepth 23 6 BoundedSeparatorB01_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB01_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB01_arc0_escapes ht hx hT
  · exact BoundedSeparatorB01_arc1_escapes ht hx hT
  · exact BoundedSeparatorB01_arc2_escapes ht hx hT

theorem BoundedSeparatorB02_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB02.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB02.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 25 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB02.arc0 BoundedSeparatorB02.cells0 BoundedSeparatorB02.arc0_chain BoundedSeparatorB02.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB02_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB02.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB02.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 25 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB02.arc1 BoundedSeparatorB02.cells1 BoundedSeparatorB02.arc1_chain BoundedSeparatorB02.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB02_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB02.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB02.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 25 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB02.arc2 BoundedSeparatorB02.cells2 BoundedSeparatorB02.arc2_chain BoundedSeparatorB02.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB02_depth : HasDepth 25 6 BoundedSeparatorB02_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB02_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB02_arc0_escapes ht hx hT
  · exact BoundedSeparatorB02_arc1_escapes ht hx hT
  · exact BoundedSeparatorB02_arc2_escapes ht hx hT

theorem BoundedSeparatorB03_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB03.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB03.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 35 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB03.arc0 BoundedSeparatorB03.cells0 BoundedSeparatorB03.arc0_chain BoundedSeparatorB03.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB03_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB03.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB03.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 35 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB03.arc1 BoundedSeparatorB03.cells1 BoundedSeparatorB03.arc1_chain BoundedSeparatorB03.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB03_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB03.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB03.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 35 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB03.arc2 BoundedSeparatorB03.cells2 BoundedSeparatorB03.arc2_chain BoundedSeparatorB03.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB03_depth : HasDepth 35 6 BoundedSeparatorB03_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB03_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB03_arc0_escapes ht hx hT
  · exact BoundedSeparatorB03_arc1_escapes ht hx hT
  · exact BoundedSeparatorB03_arc2_escapes ht hx hT

theorem BoundedSeparatorB04_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB04.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB04.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 36 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB04.arc0 BoundedSeparatorB04.cells0 BoundedSeparatorB04.arc0_chain BoundedSeparatorB04.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB04_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB04.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB04.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 36 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB04.arc1 BoundedSeparatorB04.cells1 BoundedSeparatorB04.arc1_chain BoundedSeparatorB04.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB04_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB04.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB04.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 36 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB04.arc2 BoundedSeparatorB04.cells2 BoundedSeparatorB04.arc2_chain BoundedSeparatorB04.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB04_depth : HasDepth 36 6 BoundedSeparatorB04_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB04_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB04_arc0_escapes ht hx hT
  · exact BoundedSeparatorB04_arc1_escapes ht hx hT
  · exact BoundedSeparatorB04_arc2_escapes ht hx hT

theorem BoundedSeparatorB05_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB05.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB05.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 49 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB05.arc0 BoundedSeparatorB05.cells0 BoundedSeparatorB05.arc0_chain BoundedSeparatorB05.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB05_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB05.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB05.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 49 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB05.arc1 BoundedSeparatorB05.cells1 BoundedSeparatorB05.arc1_chain BoundedSeparatorB05.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB05_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB05.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB05.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 49 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB05.arc2 BoundedSeparatorB05.cells2 BoundedSeparatorB05.arc2_chain BoundedSeparatorB05.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB05_depth : HasDepth 49 6 BoundedSeparatorB05_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB05_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB05_arc0_escapes ht hx hT
  · exact BoundedSeparatorB05_arc1_escapes ht hx hT
  · exact BoundedSeparatorB05_arc2_escapes ht hx hT

theorem BoundedSeparatorB06_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB06.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB06.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 64 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB06.arc0 BoundedSeparatorB06.cells0 BoundedSeparatorB06.arc0_chain BoundedSeparatorB06.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB06_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB06.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB06.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 64 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB06.arc1 BoundedSeparatorB06.cells1 BoundedSeparatorB06.arc1_chain BoundedSeparatorB06.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB06_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB06.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB06.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 64 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB06.arc2 BoundedSeparatorB06.cells2 BoundedSeparatorB06.arc2_chain BoundedSeparatorB06.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB06_depth : HasDepth 64 6 BoundedSeparatorB06_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB06_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB06_arc0_escapes ht hx hT
  · exact BoundedSeparatorB06_arc1_escapes ht hx hT
  · exact BoundedSeparatorB06_arc2_escapes ht hx hT

theorem BoundedSeparatorB07_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB07.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB07.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 81 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB07.arc0 BoundedSeparatorB07.cells0 BoundedSeparatorB07.arc0_chain BoundedSeparatorB07.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB07_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB07.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB07.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 81 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB07.arc1 BoundedSeparatorB07.cells1 BoundedSeparatorB07.arc1_chain BoundedSeparatorB07.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB07_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB07.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB07.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 81 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB07.arc2 BoundedSeparatorB07.cells2 BoundedSeparatorB07.arc2_chain BoundedSeparatorB07.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB07_depth : HasDepth 81 6 BoundedSeparatorB07_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB07_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB07_arc0_escapes ht hx hT
  · exact BoundedSeparatorB07_arc1_escapes ht hx hT
  · exact BoundedSeparatorB07_arc2_escapes ht hx hT

theorem BoundedSeparatorB08_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB08.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB08.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 98 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB08.arc0 BoundedSeparatorB08.cells0 BoundedSeparatorB08.arc0_chain BoundedSeparatorB08.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB08_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB08.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB08.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 98 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB08.arc1 BoundedSeparatorB08.cells1 BoundedSeparatorB08.arc1_chain BoundedSeparatorB08.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB08_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB08.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB08.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 98 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB08.arc2 BoundedSeparatorB08.cells2 BoundedSeparatorB08.arc2_chain BoundedSeparatorB08.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB08_depth : HasDepth 98 6 BoundedSeparatorB08_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB08_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB08_arc0_escapes ht hx hT
  · exact BoundedSeparatorB08_arc1_escapes ht hx hT
  · exact BoundedSeparatorB08_arc2_escapes ht hx hT

theorem BoundedSeparatorB09_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB09.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB09.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 100 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB09.arc0 BoundedSeparatorB09.cells0 BoundedSeparatorB09.arc0_chain BoundedSeparatorB09.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB09_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB09.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB09.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 100 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB09.arc1 BoundedSeparatorB09.cells1 BoundedSeparatorB09.arc1_chain BoundedSeparatorB09.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB09_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB09.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB09.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 100 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB09.arc2 BoundedSeparatorB09.cells2 BoundedSeparatorB09.arc2_chain BoundedSeparatorB09.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB09_depth : HasDepth 100 6 BoundedSeparatorB09_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB09_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB09_arc0_escapes ht hx hT
  · exact BoundedSeparatorB09_arc1_escapes ht hx hT
  · exact BoundedSeparatorB09_arc2_escapes ht hx hT

theorem BoundedSeparatorB10_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB10.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB10.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 121 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB10.arc0 BoundedSeparatorB10.cells0 BoundedSeparatorB10.arc0_chain BoundedSeparatorB10.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB10_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB10.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB10.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 121 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB10.arc1 BoundedSeparatorB10.cells1 BoundedSeparatorB10.arc1_chain BoundedSeparatorB10.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB10_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB10.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB10.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 121 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB10.arc2 BoundedSeparatorB10.cells2 BoundedSeparatorB10.arc2_chain BoundedSeparatorB10.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB10_depth : HasDepth 121 6 BoundedSeparatorB10_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB10_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB10_arc0_escapes ht hx hT
  · exact BoundedSeparatorB10_arc1_escapes ht hx hT
  · exact BoundedSeparatorB10_arc2_escapes ht hx hT

theorem BoundedSeparatorB11_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB11.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB11.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 144 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB11.arc0 BoundedSeparatorB11.cells0 BoundedSeparatorB11.arc0_chain BoundedSeparatorB11.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB11_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB11.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB11.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 144 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB11.arc1 BoundedSeparatorB11.cells1 BoundedSeparatorB11.arc1_chain BoundedSeparatorB11.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB11_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB11.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB11.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 144 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB11.arc2 BoundedSeparatorB11.cells2 BoundedSeparatorB11.arc2_chain BoundedSeparatorB11.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB11_depth : HasDepth 144 6 BoundedSeparatorB11_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB11_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB11_arc0_escapes ht hx hT
  · exact BoundedSeparatorB11_arc1_escapes ht hx hT
  · exact BoundedSeparatorB11_arc2_escapes ht hx hT

theorem BoundedSeparatorB12_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB12.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB12.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 169 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB12.arc0 BoundedSeparatorB12.cells0 BoundedSeparatorB12.arc0_chain BoundedSeparatorB12.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB12_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB12.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB12.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 169 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB12.arc1 BoundedSeparatorB12.cells1 BoundedSeparatorB12.arc1_chain BoundedSeparatorB12.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB12_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB12.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB12.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 169 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB12.arc2 BoundedSeparatorB12.cells2 BoundedSeparatorB12.arc2_chain BoundedSeparatorB12.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB12_depth : HasDepth 169 6 BoundedSeparatorB12_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB12_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB12_arc0_escapes ht hx hT
  · exact BoundedSeparatorB12_arc1_escapes ht hx hT
  · exact BoundedSeparatorB12_arc2_escapes ht hx hT

theorem BoundedSeparatorB13_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB13.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB13.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 196 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB13.arc0 BoundedSeparatorB13.cells0 BoundedSeparatorB13.arc0_chain BoundedSeparatorB13.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB13_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB13.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB13.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 196 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB13.arc1 BoundedSeparatorB13.cells1 BoundedSeparatorB13.arc1_chain BoundedSeparatorB13.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB13_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB13.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB13.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 196 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB13.arc2 BoundedSeparatorB13.cells2 BoundedSeparatorB13.arc2_chain BoundedSeparatorB13.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB13_depth : HasDepth 196 6 BoundedSeparatorB13_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB13_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB13_arc0_escapes ht hx hT
  · exact BoundedSeparatorB13_arc1_escapes ht hx hT
  · exact BoundedSeparatorB13_arc2_escapes ht hx hT

theorem BoundedSeparatorB14_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB14.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB14.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 225 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB14.arc0 BoundedSeparatorB14.cells0 BoundedSeparatorB14.arc0_chain BoundedSeparatorB14.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB14_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB14.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB14.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 225 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB14.arc1 BoundedSeparatorB14.cells1 BoundedSeparatorB14.arc1_chain BoundedSeparatorB14.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB14_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB14.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB14.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 225 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB14.arc2 BoundedSeparatorB14.cells2 BoundedSeparatorB14.arc2_chain BoundedSeparatorB14.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB14_arc3_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB14.arc3 t) (hT:z.im^2=arcT BoundedSeparatorB14.arc3 t) :
    ∃N≤6,1<z.re ∧ Escapes 225 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB14.arc3 BoundedSeparatorB14.cells3 BoundedSeparatorB14.arc3_chain BoundedSeparatorB14.arc3_checks ht hx hT⟩

theorem BoundedSeparatorB14_depth : HasDepth 225 6 BoundedSeparatorB14_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB14_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact BoundedSeparatorB14_arc0_escapes ht hx hT
  · exact BoundedSeparatorB14_arc1_escapes ht hx hT
  · exact BoundedSeparatorB14_arc2_escapes ht hx hT
  · exact BoundedSeparatorB14_arc3_escapes ht hx hT

theorem BoundedSeparatorB15_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB15.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB15.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 256 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB15.arc0 BoundedSeparatorB15.cells0 BoundedSeparatorB15.arc0_chain BoundedSeparatorB15.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB15_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB15.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB15.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 256 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB15.arc1 BoundedSeparatorB15.cells1 BoundedSeparatorB15.arc1_chain BoundedSeparatorB15.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB15_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB15.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB15.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 256 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB15.arc2 BoundedSeparatorB15.cells2 BoundedSeparatorB15.arc2_chain BoundedSeparatorB15.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB15_depth : HasDepth 256 6 BoundedSeparatorB15_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB15_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB15_arc0_escapes ht hx hT
  · exact BoundedSeparatorB15_arc1_escapes ht hx hT
  · exact BoundedSeparatorB15_arc2_escapes ht hx hT

theorem BoundedSeparatorB16_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB16.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB16.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 289 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB16.arc0 BoundedSeparatorB16.cells0 BoundedSeparatorB16.arc0_chain BoundedSeparatorB16.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB16_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB16.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB16.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 289 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB16.arc1 BoundedSeparatorB16.cells1 BoundedSeparatorB16.arc1_chain BoundedSeparatorB16.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB16_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB16.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB16.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 289 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB16.arc2 BoundedSeparatorB16.cells2 BoundedSeparatorB16.arc2_chain BoundedSeparatorB16.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB16_depth : HasDepth 289 6 BoundedSeparatorB16_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB16_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB16_arc0_escapes ht hx hT
  · exact BoundedSeparatorB16_arc1_escapes ht hx hT
  · exact BoundedSeparatorB16_arc2_escapes ht hx hT

theorem BoundedSeparatorB17_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB17.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB17.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 324 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB17.arc0 BoundedSeparatorB17.cells0 BoundedSeparatorB17.arc0_chain BoundedSeparatorB17.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB17_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB17.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB17.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 324 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB17.arc1 BoundedSeparatorB17.cells1 BoundedSeparatorB17.arc1_chain BoundedSeparatorB17.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB17_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB17.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB17.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 324 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB17.arc2 BoundedSeparatorB17.cells2 BoundedSeparatorB17.arc2_chain BoundedSeparatorB17.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB17_depth : HasDepth 324 6 BoundedSeparatorB17_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB17_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB17_arc0_escapes ht hx hT
  · exact BoundedSeparatorB17_arc1_escapes ht hx hT
  · exact BoundedSeparatorB17_arc2_escapes ht hx hT

theorem BoundedSeparatorB18_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB18.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB18.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 361 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB18.arc0 BoundedSeparatorB18.cells0 BoundedSeparatorB18.arc0_chain BoundedSeparatorB18.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB18_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB18.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB18.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 361 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB18.arc1 BoundedSeparatorB18.cells1 BoundedSeparatorB18.arc1_chain BoundedSeparatorB18.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB18_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB18.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB18.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 361 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB18.arc2 BoundedSeparatorB18.cells2 BoundedSeparatorB18.arc2_chain BoundedSeparatorB18.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB18_depth : HasDepth 361 6 BoundedSeparatorB18_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB18_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB18_arc0_escapes ht hx hT
  · exact BoundedSeparatorB18_arc1_escapes ht hx hT
  · exact BoundedSeparatorB18_arc2_escapes ht hx hT

theorem BoundedSeparatorB19_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB19.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB19.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 400 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB19.arc0 BoundedSeparatorB19.cells0 BoundedSeparatorB19.arc0_chain BoundedSeparatorB19.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB19_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB19.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB19.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 400 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB19.arc1 BoundedSeparatorB19.cells1 BoundedSeparatorB19.arc1_chain BoundedSeparatorB19.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB19_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB19.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB19.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 400 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB19.arc2 BoundedSeparatorB19.cells2 BoundedSeparatorB19.arc2_chain BoundedSeparatorB19.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB19_depth : HasDepth 400 6 BoundedSeparatorB19_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB19_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB19_arc0_escapes ht hx hT
  · exact BoundedSeparatorB19_arc1_escapes ht hx hT
  · exact BoundedSeparatorB19_arc2_escapes ht hx hT

theorem BoundedSeparatorB20_arc0_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB20.arc0 t) (hT:z.im^2=arcT BoundedSeparatorB20.arc0 t) :
    ∃N≤6,1<z.re ∧ Escapes 441 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB20.arc0 BoundedSeparatorB20.cells0 BoundedSeparatorB20.arc0_chain BoundedSeparatorB20.arc0_checks ht hx hT⟩

theorem BoundedSeparatorB20_arc1_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB20.arc1 t) (hT:z.im^2=arcT BoundedSeparatorB20.arc1 t) :
    ∃N≤6,1<z.re ∧ Escapes 441 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB20.arc1 BoundedSeparatorB20.cells1 BoundedSeparatorB20.arc1_chain BoundedSeparatorB20.arc1_checks ht hx hT⟩

theorem BoundedSeparatorB20_arc2_escapes {t : ℝ} (ht:t∈Icc 0 1) {z:ℂ}
    (hx:z.re=arcX BoundedSeparatorB20.arc2 t) (hT:z.im^2=arcT BoundedSeparatorB20.arc2 t) :
    ∃N≤6,1<z.re ∧ Escapes 441 z N (2*z.re,1) := by
  exact ⟨6,by norm_num,bounded_checked_arc_escapes BoundedSeparatorB20.arc2 BoundedSeparatorB20.cells2 BoundedSeparatorB20.arc2_chain BoundedSeparatorB20.arc2_checks ht hx hT⟩

theorem BoundedSeparatorB20_depth : HasDepth 441 6 BoundedSeparatorB20_arcs := by
  intro arc ha t ht z hx hT
  simp only [BoundedSeparatorB20_arcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact BoundedSeparatorB20_arc0_escapes ht hx hT
  · exact BoundedSeparatorB20_arc1_escapes ht hx hT
  · exact BoundedSeparatorB20_arc2_escapes ht hx hT

theorem binary_depth : HasDepth 1 35 binaryArcs := by
  intro arc ha t ht z hx hT
  simp only [binaryArcs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact BinarySeparatorArc0_arc0_escapes ht hx hT
  · exact BinarySeparatorArc1_arc0_escapes ht hx hT
  · exact BinarySeparatorArc2_arc0_escapes ht hx hT
  · exact BinarySeparatorArc3_arc0_escapes ht hx hT
  · exact BinarySeparatorArc4_arc0_escapes ht hx hT
  · exact BinarySeparatorArc5_arc0_escapes ht hx hT
  · exact BinarySeparatorArc6_arc0_escapes ht hx hT
  · exact BinarySeparatorArc7_arc0_escapes ht hx hT
  · exact BinarySeparatorArc8_arc0_escapes ht hx hT

theorem depth_mono_height {h H bound : ℕ} {arcs : List Arc} (hh:h≤H)
    (hd:HasDepth H bound arcs) : HasDepth h bound arcs := by
  intro a ha t ht z hx hT
  obtain ⟨N,hN,hr,he⟩ := hd a ha t ht z hx hT
  exact ⟨N,hN,hr,escapes_mono_height hh he⟩

end ArithmeticTopology.ExactCertificateDepths
#print axioms ArithmeticTopology.ExactCertificateDepths.binary_depth
#print axioms ArithmeticTopology.ExactCertificateDepths.BoundedSeparatorB14_depth
