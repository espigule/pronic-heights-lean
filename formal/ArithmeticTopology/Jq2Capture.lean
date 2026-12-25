import ArithmeticTopology.PronicTraceBridge
import ArithmeticTopology.Jq2CheckedR0C0
import ArithmeticTopology.Jq2CheckedR0C1
import ArithmeticTopology.Jq2CheckedR0C2
import ArithmeticTopology.Jq2CheckedR0C3
import ArithmeticTopology.Jq2CheckedR0C4
import ArithmeticTopology.Jq2CheckedR0C5
import ArithmeticTopology.Jq2CheckedR0C6
import ArithmeticTopology.Jq2CheckedR0C7
import ArithmeticTopology.Jq2CheckedR1C0
import ArithmeticTopology.Jq2CheckedR1C1
import ArithmeticTopology.Jq2CheckedR1C2
import ArithmeticTopology.Jq2CheckedR1C3
import ArithmeticTopology.Jq2CheckedR1C4
import ArithmeticTopology.Jq2CheckedR1C5
import ArithmeticTopology.Jq2CheckedR1C6
import ArithmeticTopology.Jq2CheckedR1C7
import ArithmeticTopology.Jq2CheckedR1C8
import ArithmeticTopology.Jq2CheckedR2C0
import ArithmeticTopology.Jq2CheckedR2C1
import ArithmeticTopology.Jq2CheckedR2C2
import ArithmeticTopology.Jq2CheckedR2C3
import ArithmeticTopology.Jq2CheckedR2C4
import ArithmeticTopology.Jq2CheckedR2C5
import ArithmeticTopology.Jq2CheckedR2C6
import ArithmeticTopology.Jq2CheckedR2C7
import ArithmeticTopology.Jq2CheckedR3C0
import ArithmeticTopology.Jq2CheckedR3C1
import ArithmeticTopology.Jq2CheckedR3C2
import ArithmeticTopology.Jq2CheckedR3C3
import ArithmeticTopology.Jq2CheckedR3C4
import ArithmeticTopology.Jq2CheckedR3C5
import ArithmeticTopology.Jq2CheckedR3C6
import ArithmeticTopology.Jq2CheckedR3C7
import ArithmeticTopology.Jq2CheckedR3C8
import ArithmeticTopology.Jq2CheckedR3C9

noncomputable section
namespace ArithmeticTopology.Jq2Capture
open Jq2Margins ShortWordMargins
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def phase (q x:ℝ) : ℝ := q^3*(q-x-1/(2*q))

private theorem interpolate {l r y:ℝ} (hl:l≤y) (hr:y≤r) :
    ∃t:ℝ,0≤t ∧ t≤1 ∧ l+(r-l)*t=y := by
  by_cases he:l=r
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  have hw:0<r-l := by have hh:l≤r := hl.trans hr; exact sub_pos.mpr (lt_of_le_of_ne hh he)
  refine ⟨(y-l)/(r-l),div_nonneg (by linarith) hw.le,?_,?_⟩
  · exact (div_le_one hw).mpr (by linarith)
  · field_simp [hw.ne']

private theorem admissible_R0C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C0 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C0 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C0 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C0 (44+4*(k:ℝ))+
      (upperR0C0 (44+4*(k:ℝ))-lowerR0C0 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C0 k t=x := by
    dsimp only [coordR0C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C0 k)
    (admissible_R0C0 hk) (R0C0_Vplus hk ht0 ht1) (R0C0_Vminus hk ht0 ht1)
    (R0C0_Splus hk ht0 ht1) (R0C0_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C1 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C1 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C1 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C1 (44+4*(k:ℝ))+
      (upperR0C1 (44+4*(k:ℝ))-lowerR0C1 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C1 k t=x := by
    dsimp only [coordR0C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C1 k)
    (admissible_R0C1 hk) (R0C1_Vplus hk ht0 ht1) (R0C1_Vminus hk ht0 ht1)
    (R0C1_Splus hk ht0 ht1) (R0C1_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C2 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C2 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C2 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C2 (44+4*(k:ℝ))+
      (upperR0C2 (44+4*(k:ℝ))-lowerR0C2 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C2 k t=x := by
    dsimp only [coordR0C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C2 k)
    (admissible_R0C2 hk) (R0C2_Vplus hk ht0 ht1) (R0C2_Vminus hk ht0 ht1)
    (R0C2_Splus hk ht0 ht1) (R0C2_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C3 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C3 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C3 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C3 (44+4*(k:ℝ))+
      (upperR0C3 (44+4*(k:ℝ))-lowerR0C3 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C3 k t=x := by
    dsimp only [coordR0C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C3 k)
    (admissible_R0C3 hk) (R0C3_Vplus hk ht0 ht1) (R0C3_Vminus hk ht0 ht1)
    (R0C3_Splus hk ht0 ht1) (R0C3_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C4 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C4 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C4 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C4 (44+4*(k:ℝ))+
      (upperR0C4 (44+4*(k:ℝ))-lowerR0C4 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C4 k t=x := by
    dsimp only [coordR0C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C4 k)
    (admissible_R0C4 hk) (R0C4_Vplus hk ht0 ht1) (R0C4_Vminus hk ht0 ht1)
    (R0C4_Splus hk ht0 ht1) (R0C4_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C5 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C5 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C5 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C5 (44+4*(k:ℝ))+
      (upperR0C5 (44+4*(k:ℝ))-lowerR0C5 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C5 k t=x := by
    dsimp only [coordR0C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C5 k)
    (admissible_R0C5 hk) (R0C5_Vplus hk ht0 ht1) (R0C5_Vminus hk ht0 ht1)
    (R0C5_Splus hk ht0 ht1) (R0C5_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C6 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C6 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C6 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C6 (44+4*(k:ℝ))+
      (upperR0C6 (44+4*(k:ℝ))-lowerR0C6 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C6 k t=x := by
    dsimp only [coordR0C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C6 k)
    (admissible_R0C6 hk) (R0C6_Vplus hk ht0 ht1) (R0C6_Vminus hk ht0 ht1)
    (R0C6_Splus hk ht0 ht1) (R0C6_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R0C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C7 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R0C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C7 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C7 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(44:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C7 (44+4*(k:ℝ))+
      (upperR0C7 (44+4*(k:ℝ))-lowerR0C7 (44+4*(k:ℝ)))*t=
      (44+4*(k:ℝ))^3*(44+4*(k:ℝ)-x-1/(2*(44+4*(k:ℝ)))) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C7 k t=x := by
    dsimp only [coordR0C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C7 k)
    (admissible_R0C7 hk) (R0C7_Vplus hk ht0 ht1) (R0C7_Vminus hk ht0 ht1)
    (R0C7_Splus hk ht0 ht1) (R0C7_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C0 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C0 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C0 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C0 (45+4*(k:ℝ))+
      (upperR1C0 (45+4*(k:ℝ))-lowerR1C0 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C0 k t=x := by
    dsimp only [coordR1C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C0 k)
    (admissible_R1C0 hk) (R1C0_Vplus hk ht0 ht1) (R1C0_Vminus hk ht0 ht1)
    (R1C0_Splus hk ht0 ht1) (R1C0_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C1 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C1 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C1 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C1 (45+4*(k:ℝ))+
      (upperR1C1 (45+4*(k:ℝ))-lowerR1C1 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C1 k t=x := by
    dsimp only [coordR1C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C1 k)
    (admissible_R1C1 hk) (R1C1_Vplus hk ht0 ht1) (R1C1_Vminus hk ht0 ht1)
    (R1C1_Splus hk ht0 ht1) (R1C1_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C2 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C2 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C2 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C2 (45+4*(k:ℝ))+
      (upperR1C2 (45+4*(k:ℝ))-lowerR1C2 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C2 k t=x := by
    dsimp only [coordR1C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C2 k)
    (admissible_R1C2 hk) (R1C2_Vplus hk ht0 ht1) (R1C2_Vminus hk ht0 ht1)
    (R1C2_Splus hk ht0 ht1) (R1C2_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C3 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C3 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C3 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C3 (45+4*(k:ℝ))+
      (upperR1C3 (45+4*(k:ℝ))-lowerR1C3 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C3 k t=x := by
    dsimp only [coordR1C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C3 k)
    (admissible_R1C3 hk) (R1C3_Vplus hk ht0 ht1) (R1C3_Vminus hk ht0 ht1)
    (R1C3_Splus hk ht0 ht1) (R1C3_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C4 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C4 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C4 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C4 (45+4*(k:ℝ))+
      (upperR1C4 (45+4*(k:ℝ))-lowerR1C4 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C4 k t=x := by
    dsimp only [coordR1C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C4 k)
    (admissible_R1C4 hk) (R1C4_Vplus hk ht0 ht1) (R1C4_Vminus hk ht0 ht1)
    (R1C4_Splus hk ht0 ht1) (R1C4_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C5 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C5 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C5 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C5 (45+4*(k:ℝ))+
      (upperR1C5 (45+4*(k:ℝ))-lowerR1C5 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C5 k t=x := by
    dsimp only [coordR1C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C5 k)
    (admissible_R1C5 hk) (R1C5_Vplus hk ht0 ht1) (R1C5_Vminus hk ht0 ht1)
    (R1C5_Splus hk ht0 ht1) (R1C5_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C6 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C6 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C6 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C6 (45+4*(k:ℝ))+
      (upperR1C6 (45+4*(k:ℝ))-lowerR1C6 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C6 k t=x := by
    dsimp only [coordR1C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C6 k)
    (admissible_R1C6 hk) (R1C6_Vplus hk ht0 ht1) (R1C6_Vminus hk ht0 ht1)
    (R1C6_Splus hk ht0 ht1) (R1C6_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C7 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C7 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C7 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C7 (45+4*(k:ℝ))+
      (upperR1C7 (45+4*(k:ℝ))-lowerR1C7 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C7 k t=x := by
    dsimp only [coordR1C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C7 k)
    (admissible_R1C7 hk) (R1C7_Vplus hk ht0 ht1) (R1C7_Vminus hk ht0 ht1)
    (R1C7_Splus hk ht0 ht1) (R1C7_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R1C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C8 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R1C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C8 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C8 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(45:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C8 (45+4*(k:ℝ))+
      (upperR1C8 (45+4*(k:ℝ))-lowerR1C8 (45+4*(k:ℝ)))*t=
      (45+4*(k:ℝ))^3*(45+4*(k:ℝ)-x-1/(2*(45+4*(k:ℝ)))) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C8 k t=x := by
    dsimp only [coordR1C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C8 k)
    (admissible_R1C8 hk) (R1C8_Vplus hk ht0 ht1) (R1C8_Vminus hk ht0 ht1)
    (R1C8_Splus hk ht0 ht1) (R1C8_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C0 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C0 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C0 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C0 (46+4*(k:ℝ))+
      (upperR2C0 (46+4*(k:ℝ))-lowerR2C0 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C0 k t=x := by
    dsimp only [coordR2C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C0 k)
    (admissible_R2C0 hk) (R2C0_Vplus hk ht0 ht1) (R2C0_Vminus hk ht0 ht1)
    (R2C0_Splus hk ht0 ht1) (R2C0_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C1 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C1 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C1 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C1 (46+4*(k:ℝ))+
      (upperR2C1 (46+4*(k:ℝ))-lowerR2C1 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C1 k t=x := by
    dsimp only [coordR2C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C1 k)
    (admissible_R2C1 hk) (R2C1_Vplus hk ht0 ht1) (R2C1_Vminus hk ht0 ht1)
    (R2C1_Splus hk ht0 ht1) (R2C1_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C2 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C2 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C2 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C2 (46+4*(k:ℝ))+
      (upperR2C2 (46+4*(k:ℝ))-lowerR2C2 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C2 k t=x := by
    dsimp only [coordR2C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C2 k)
    (admissible_R2C2 hk) (R2C2_Vplus hk ht0 ht1) (R2C2_Vminus hk ht0 ht1)
    (R2C2_Splus hk ht0 ht1) (R2C2_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C3 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C3 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C3 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C3 (46+4*(k:ℝ))+
      (upperR2C3 (46+4*(k:ℝ))-lowerR2C3 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C3 k t=x := by
    dsimp only [coordR2C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C3 k)
    (admissible_R2C3 hk) (R2C3_Vplus hk ht0 ht1) (R2C3_Vminus hk ht0 ht1)
    (R2C3_Splus hk ht0 ht1) (R2C3_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C4 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C4 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C4 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C4 (46+4*(k:ℝ))+
      (upperR2C4 (46+4*(k:ℝ))-lowerR2C4 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C4 k t=x := by
    dsimp only [coordR2C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C4 k)
    (admissible_R2C4 hk) (R2C4_Vplus hk ht0 ht1) (R2C4_Vminus hk ht0 ht1)
    (R2C4_Splus hk ht0 ht1) (R2C4_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C5 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C5 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C5 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C5 (46+4*(k:ℝ))+
      (upperR2C5 (46+4*(k:ℝ))-lowerR2C5 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C5 k t=x := by
    dsimp only [coordR2C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C5 k)
    (admissible_R2C5 hk) (R2C5_Vplus hk ht0 ht1) (R2C5_Vminus hk ht0 ht1)
    (R2C5_Splus hk ht0 ht1) (R2C5_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C6 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C6 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C6 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C6 (46+4*(k:ℝ))+
      (upperR2C6 (46+4*(k:ℝ))-lowerR2C6 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C6 k t=x := by
    dsimp only [coordR2C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C6 k)
    (admissible_R2C6 hk) (R2C6_Vplus hk ht0 ht1) (R2C6_Vminus hk ht0 ht1)
    (R2C6_Splus hk ht0 ht1) (R2C6_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R2C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C7 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R2C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C7 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C7 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(46:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C7 (46+4*(k:ℝ))+
      (upperR2C7 (46+4*(k:ℝ))-lowerR2C7 (46+4*(k:ℝ)))*t=
      (46+4*(k:ℝ))^3*(46+4*(k:ℝ)-x-1/(2*(46+4*(k:ℝ)))) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C7 k t=x := by
    dsimp only [coordR2C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C7 k)
    (admissible_R2C7 hk) (R2C7_Vplus hk ht0 ht1) (R2C7_Vminus hk ht0 ht1)
    (R2C7_Splus hk ht0 ht1) (R2C7_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C0 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C0 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C0 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C0 (47+4*(k:ℝ))+
      (upperR3C0 (47+4*(k:ℝ))-lowerR3C0 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C0 k t=x := by
    dsimp only [coordR3C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C0 k)
    (admissible_R3C0 hk) (R3C0_Vplus hk ht0 ht1) (R3C0_Vminus hk ht0 ht1)
    (R3C0_Splus hk ht0 ht1) (R3C0_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C1 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C1 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C1 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C1 (47+4*(k:ℝ))+
      (upperR3C1 (47+4*(k:ℝ))-lowerR3C1 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C1 k t=x := by
    dsimp only [coordR3C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C1 k)
    (admissible_R3C1 hk) (R3C1_Vplus hk ht0 ht1) (R3C1_Vminus hk ht0 ht1)
    (R3C1_Splus hk ht0 ht1) (R3C1_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C2 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C2 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C2 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C2 (47+4*(k:ℝ))+
      (upperR3C2 (47+4*(k:ℝ))-lowerR3C2 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C2 k t=x := by
    dsimp only [coordR3C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C2 k)
    (admissible_R3C2 hk) (R3C2_Vplus hk ht0 ht1) (R3C2_Vminus hk ht0 ht1)
    (R3C2_Splus hk ht0 ht1) (R3C2_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C3 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C3 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C3 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C3 (47+4*(k:ℝ))+
      (upperR3C3 (47+4*(k:ℝ))-lowerR3C3 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C3 k t=x := by
    dsimp only [coordR3C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C3 k)
    (admissible_R3C3 hk) (R3C3_Vplus hk ht0 ht1) (R3C3_Vminus hk ht0 ht1)
    (R3C3_Splus hk ht0 ht1) (R3C3_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C4 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C4 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C4 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C4 (47+4*(k:ℝ))+
      (upperR3C4 (47+4*(k:ℝ))-lowerR3C4 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C4 k t=x := by
    dsimp only [coordR3C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C4 k)
    (admissible_R3C4 hk) (R3C4_Vplus hk ht0 ht1) (R3C4_Vminus hk ht0 ht1)
    (R3C4_Splus hk ht0 ht1) (R3C4_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C5 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C5 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C5 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C5 (47+4*(k:ℝ))+
      (upperR3C5 (47+4*(k:ℝ))-lowerR3C5 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C5 k t=x := by
    dsimp only [coordR3C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C5 k)
    (admissible_R3C5 hk) (R3C5_Vplus hk ht0 ht1) (R3C5_Vminus hk ht0 ht1)
    (R3C5_Splus hk ht0 ht1) (R3C5_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C6 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C6 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C6 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C6 (47+4*(k:ℝ))+
      (upperR3C6 (47+4*(k:ℝ))-lowerR3C6 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C6 k t=x := by
    dsimp only [coordR3C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C6 k)
    (admissible_R3C6 hk) (R3C6_Vplus hk ht0 ht1) (R3C6_Vminus hk ht0 ht1)
    (R3C6_Splus hk ht0 ht1) (R3C6_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C7 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C7 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C7 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C7 (47+4*(k:ℝ))+
      (upperR3C7 (47+4*(k:ℝ))-lowerR3C7 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C7 k t=x := by
    dsimp only [coordR3C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C7 k)
    (admissible_R3C7 hk) (R3C7_Vplus hk ht0 ht1) (R3C7_Vminus hk ht0 ht1)
    (R3C7_Splus hk ht0 ht1) (R3C7_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C8 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C8 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C8 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C8 (47+4*(k:ℝ))+
      (upperR3C8 (47+4*(k:ℝ))-lowerR3C8 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C8 k t=x := by
    dsimp only [coordR3C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C8 k)
    (admissible_R3C8 hk) (R3C8_Vplus hk ht0 ht1) (R3C8_Vminus hk ht0 ht1)
    (R3C8_Splus hk ht0 ht1) (R3C8_Sminus hk ht0 ht1)
  rwa [he] at H

private theorem admissible_R3C9 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C9 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

/-- The exact phase cell uses an actual legal integer word and gives planar interior. -/
theorem capture_R3C9 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C9 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C9 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(47:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C9 (47+4*(k:ℝ))+
      (upperR3C9 (47+4*(k:ℝ))-lowerR3C9 (47+4*(k:ℝ)))*t=
      (47+4*(k:ℝ))^3*(47+4*(k:ℝ)-x-1/(2*(47+4*(k:ℝ)))) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C9 k t=x := by
    dsimp only [coordR3C9]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C9 k)
    (admissible_R3C9 hk) (R3C9_Vplus hk ht0 ht1) (R3C9_Vminus hk ht0 ht1)
    (R3C9_Splus hk ht0 ht1) (R3C9_Sminus hk ht0 ht1)
  rwa [he] at H

end ArithmeticTopology.Jq2Capture
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C0
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C1
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C2
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C3
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C4
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C5
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C6
#print axioms ArithmeticTopology.Jq2Capture.capture_R0C7
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C0
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C1
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C2
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C3
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C4
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C5
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C6
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C7
#print axioms ArithmeticTopology.Jq2Capture.capture_R1C8
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C0
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C1
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C2
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C3
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C4
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C5
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C6
#print axioms ArithmeticTopology.Jq2Capture.capture_R2C7
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C0
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C1
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C2
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C3
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C4
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C5
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C6
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C7
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C8
#print axioms ArithmeticTopology.Jq2Capture.capture_R3C9
