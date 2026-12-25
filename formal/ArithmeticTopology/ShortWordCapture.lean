import ArithmeticTopology.ShortWordA2
import ArithmeticTopology.ShortWordB2
import ArithmeticTopology.ShortWordA3
import ArithmeticTopology.ShortWordB3
import ArithmeticTopology.ShortWordL3
import ArithmeticTopology.ShortWordU3
import ArithmeticTopology.PronicTraceBridge

noncomputable section
namespace ArithmeticTopology.ShortWordCapture
open ShortWordMargins

private theorem admissible_A2 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordA2 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordA2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_A2 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordA2 q t) (hxq : coordA2 q t < (q:ℝ)) :
    ((coordA2 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordA2 q) (admissible_A2 hq)
    (A2_Vplus hq ht0 ht1) (A2_Vminus hq ht0 ht1)
    (A2_Splus hq ht0 ht1) (A2_Sminus hq ht0 ht1)

private theorem admissible_B2 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordB2 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordB2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_B2 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordB2 q t) (hxq : coordB2 q t < (q:ℝ)) :
    ((coordB2 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordB2 q) (admissible_B2 hq)
    (B2_Vplus hq ht0 ht1) (B2_Vminus hq ht0 ht1)
    (B2_Splus hq ht0 ht1) (B2_Sminus hq ht0 ht1)

private theorem admissible_A3 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordA3 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordA3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_A3 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordA3 q t) (hxq : coordA3 q t < (q:ℝ)) :
    ((coordA3 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordA3 q) (admissible_A3 hq)
    (A3_Vplus hq ht0 ht1) (A3_Vminus hq ht0 ht1)
    (A3_Splus hq ht0 ht1) (A3_Sminus hq ht0 ht1)

private theorem admissible_B3 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordB3 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordB3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_B3 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordB3 q t) (hxq : coordB3 q t < (q:ℝ)) :
    ((coordB3 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordB3 q) (admissible_B3 hq)
    (B3_Vplus hq ht0 ht1) (B3_Vminus hq ht0 ht1)
    (B3_Splus hq ht0 ht1) (B3_Sminus hq ht0 ht1)

private theorem admissible_L3 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordL3 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordL3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_L3 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordL3 q t) (hxq : coordL3 q t < (q:ℝ)) :
    ((coordL3 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordL3 q) (admissible_L3 hq)
    (L3_Vplus hq ht0 ht1) (L3_Vminus hq ht0 ht1)
    (L3_Splus hq ht0 ht1) (L3_Sminus hq ht0 ht1)

private theorem admissible_U3 {q : ℤ} (hq : 4 ≤ q) : ∀ d ∈ wordU3 q, |d| ≤ q*(q-1) := by
  intro d hd
  simp only [wordU3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals apply abs_le.mpr; constructor <;> nlinarith

theorem capture_U3 {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 1 < coordU3 q t) (hxq : coordU3 q t < (q:ℝ)) :
    ((coordU3 q t):ℂ) ∈ interior (coreClosure (q*(q-1))) :=
  PronicTraceBridge.margins_interior hq hx hxq (wordU3 q) (admissible_U3 hq)
    (U3_Vplus hq ht0 ht1) (U3_Vminus hq ht0 ht1)
    (U3_Splus hq ht0 ht1) (U3_Sminus hq ht0 ht1)

end ArithmeticTopology.ShortWordCapture
#print axioms ArithmeticTopology.ShortWordCapture.capture_A2
#print axioms ArithmeticTopology.ShortWordCapture.capture_B2
#print axioms ArithmeticTopology.ShortWordCapture.capture_A3
#print axioms ArithmeticTopology.ShortWordCapture.capture_B3
#print axioms ArithmeticTopology.ShortWordCapture.capture_L3
#print axioms ArithmeticTopology.ShortWordCapture.capture_U3
