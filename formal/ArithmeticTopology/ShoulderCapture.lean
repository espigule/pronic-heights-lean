import ArithmeticTopology.ShoulderCheckedU40
import ArithmeticTopology.ShoulderCheckedU41
import ArithmeticTopology.ShoulderCheckedU42
import ArithmeticTopology.ShoulderCheckedU43
import ArithmeticTopology.ShoulderCheckedU44
import ArithmeticTopology.PronicTraceBridge

noncomputable section
namespace ArithmeticTopology.ShoulderCapture
open ShoulderMargins ShortWordMargins

def phase (q x:ℝ) := q^3*(q-x)

private theorem interpolate {l r y : ℝ} (hl : l≤y) (hr : y≤r) :
    ∃t:ℝ,0≤t ∧ t≤1 ∧ l+(r-l)*t=y := by
  by_cases he : l=r
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  have hw : 0<r-l := by have hh : l≤r := hl.trans hr; exact sub_pos.mpr (lt_of_le_of_ne hh he)
  refine ⟨(y-l)/(r-l),div_nonneg (by linarith) hw.le,?_,?_⟩
  · exact (div_le_one hw).mpr (by linarith)
  · field_simp [hw.ne']

theorem capture_U40 {q:ℤ} {x:ℝ} (hq:12≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU40 q≤phase q x) (hr:phase q x≤upperU40 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hqR:(12:ℝ)≤q := by exact_mod_cast hq
  have hqne:(q:ℝ)≠0 := by linarith
  have he:coordU40 q t=x := by
    unfold coordU40
    rw [ht]
    unfold phase
    field_simp
  have hadm:∀d∈wordU40 q,|d|≤q*(q-1) := by
    intro d hd
    simp only [wordU40,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q-12)]
  obtain ⟨hvp,hvm,hsp,hsm⟩ := U40_margins hq ht0 ht1
  rw [he] at hvp hvm hsp hsm
  exact PronicTraceBridge.margins_interior (by omega) hx hxq (wordU40 q) hadm hvp hvm hsp hsm

theorem capture_U41 {q:ℤ} {x:ℝ} (hq:12≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU41 q≤phase q x) (hr:phase q x≤upperU41 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hqR:(12:ℝ)≤q := by exact_mod_cast hq
  have hqne:(q:ℝ)≠0 := by linarith
  have he:coordU41 q t=x := by
    unfold coordU41
    rw [ht]
    unfold phase
    field_simp
  have hadm:∀d∈wordU41 q,|d|≤q*(q-1) := by
    intro d hd
    simp only [wordU41,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q-12)]
  obtain ⟨hvp,hvm,hsp,hsm⟩ := U41_margins hq ht0 ht1
  rw [he] at hvp hvm hsp hsm
  exact PronicTraceBridge.margins_interior (by omega) hx hxq (wordU41 q) hadm hvp hvm hsp hsm

theorem capture_U42 {q:ℤ} {x:ℝ} (hq:12≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU42 q≤phase q x) (hr:phase q x≤upperU42 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hqR:(12:ℝ)≤q := by exact_mod_cast hq
  have hqne:(q:ℝ)≠0 := by linarith
  have he:coordU42 q t=x := by
    unfold coordU42
    rw [ht]
    unfold phase
    field_simp
  have hadm:∀d∈wordU42 q,|d|≤q*(q-1) := by
    intro d hd
    simp only [wordU42,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q-12)]
  obtain ⟨hvp,hvm,hsp,hsm⟩ := U42_margins hq ht0 ht1
  rw [he] at hvp hvm hsp hsm
  exact PronicTraceBridge.margins_interior (by omega) hx hxq (wordU42 q) hadm hvp hvm hsp hsm

theorem capture_U43 {q:ℤ} {x:ℝ} (hq:12≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU43 q≤phase q x) (hr:phase q x≤upperU43 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hqR:(12:ℝ)≤q := by exact_mod_cast hq
  have hqne:(q:ℝ)≠0 := by linarith
  have he:coordU43 q t=x := by
    unfold coordU43
    rw [ht]
    unfold phase
    field_simp
  have hadm:∀d∈wordU43 q,|d|≤q*(q-1) := by
    intro d hd
    simp only [wordU43,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q-12)]
  obtain ⟨hvp,hvm,hsp,hsm⟩ := U43_margins hq ht0 ht1
  rw [he] at hvp hvm hsp hsm
  exact PronicTraceBridge.margins_interior (by omega) hx hxq (wordU43 q) hadm hvp hvm hsp hsm

theorem capture_U44 {q:ℤ} {x:ℝ} (hq:12≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU44 q≤phase q x) (hr:phase q x≤upperU44 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hqR:(12:ℝ)≤q := by exact_mod_cast hq
  have hqne:(q:ℝ)≠0 := by linarith
  have he:coordU44 q t=x := by
    unfold coordU44
    rw [ht]
    unfold phase
    field_simp
  have hadm:∀d∈wordU44 q,|d|≤q*(q-1) := by
    intro d hd
    simp only [wordU44,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q-12)]
  obtain ⟨hvp,hvm,hsp,hsm⟩ := U44_margins hq ht0 ht1
  rw [he] at hvp hvm hsp hsm
  exact PronicTraceBridge.margins_interior (by omega) hx hxq (wordU44 q) hadm hvp hvm hsp hsm

end ArithmeticTopology.ShoulderCapture
#print axioms ArithmeticTopology.ShoulderCapture.capture_U40
#print axioms ArithmeticTopology.ShoulderCapture.capture_U41
#print axioms ArithmeticTopology.ShoulderCapture.capture_U42
#print axioms ArithmeticTopology.ShoulderCapture.capture_U43
#print axioms ArithmeticTopology.ShoulderCapture.capture_U44
