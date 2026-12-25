import ArithmeticTopology.PronicTraceBridge
import ArithmeticTopology.Jq3Addresses
import ArithmeticTopology.Jq3CheckedR0C0
import ArithmeticTopology.Jq3CheckedR0C1
import ArithmeticTopology.Jq3CheckedR0C2
import ArithmeticTopology.Jq3CheckedR0C3
import ArithmeticTopology.Jq3CheckedR0C4
import ArithmeticTopology.Jq3CheckedR0C5
import ArithmeticTopology.Jq3CheckedR0C6
import ArithmeticTopology.Jq3CheckedR0C7
import ArithmeticTopology.Jq3CheckedR0C8
import ArithmeticTopology.Jq3CheckedR0C9
import ArithmeticTopology.Jq3CheckedR0C10
import ArithmeticTopology.Jq3CheckedR0C11
import ArithmeticTopology.Jq3CheckedR0C12
import ArithmeticTopology.Jq3CheckedR0C13
import ArithmeticTopology.Jq3CheckedR0C14
import ArithmeticTopology.Jq3CheckedR0C15
import ArithmeticTopology.Jq3CheckedR0C16
import ArithmeticTopology.Jq3CheckedR0C17
import ArithmeticTopology.Jq3CheckedR0C18
import ArithmeticTopology.Jq3CheckedR1C0
import ArithmeticTopology.Jq3CheckedR1C1
import ArithmeticTopology.Jq3CheckedR1C2
import ArithmeticTopology.Jq3CheckedR1C3
import ArithmeticTopology.Jq3CheckedR1C4
import ArithmeticTopology.Jq3CheckedR1C5
import ArithmeticTopology.Jq3CheckedR1C6
import ArithmeticTopology.Jq3CheckedR1C7
import ArithmeticTopology.Jq3CheckedR1C8
import ArithmeticTopology.Jq3CheckedR1C9
import ArithmeticTopology.Jq3CheckedR1C10
import ArithmeticTopology.Jq3CheckedR1C11
import ArithmeticTopology.Jq3CheckedR1C12
import ArithmeticTopology.Jq3CheckedR1C13
import ArithmeticTopology.Jq3CheckedR1C14
import ArithmeticTopology.Jq3CheckedR1C15
import ArithmeticTopology.Jq3CheckedR1C16
import ArithmeticTopology.Jq3CheckedR1C17
import ArithmeticTopology.Jq3CheckedR2C0
import ArithmeticTopology.Jq3CheckedR2C1
import ArithmeticTopology.Jq3CheckedR2C2
import ArithmeticTopology.Jq3CheckedR2C3
import ArithmeticTopology.Jq3CheckedR2C4
import ArithmeticTopology.Jq3CheckedR2C5
import ArithmeticTopology.Jq3CheckedR2C6
import ArithmeticTopology.Jq3CheckedR2C7
import ArithmeticTopology.Jq3CheckedR2C8
import ArithmeticTopology.Jq3CheckedR2C9
import ArithmeticTopology.Jq3CheckedR2C10
import ArithmeticTopology.Jq3CheckedR2C11
import ArithmeticTopology.Jq3CheckedR2C12
import ArithmeticTopology.Jq3CheckedR2C13
import ArithmeticTopology.Jq3CheckedR2C14
import ArithmeticTopology.Jq3CheckedR2C15
import ArithmeticTopology.Jq3CheckedR2C16
import ArithmeticTopology.Jq3CheckedR2C17
import ArithmeticTopology.Jq3CheckedR2C18
import ArithmeticTopology.Jq3CheckedR3C0
import ArithmeticTopology.Jq3CheckedR3C1
import ArithmeticTopology.Jq3CheckedR3C2
import ArithmeticTopology.Jq3CheckedR3C3
import ArithmeticTopology.Jq3CheckedR3C4
import ArithmeticTopology.Jq3CheckedR3C5
import ArithmeticTopology.Jq3CheckedR3C6
import ArithmeticTopology.Jq3CheckedR3C7
import ArithmeticTopology.Jq3CheckedR3C8
import ArithmeticTopology.Jq3CheckedR3C9
import ArithmeticTopology.Jq3CheckedR3C10
import ArithmeticTopology.Jq3CheckedR3C11
import ArithmeticTopology.Jq3CheckedR3C12
import ArithmeticTopology.Jq3CheckedR3C13
import ArithmeticTopology.Jq3CheckedR3C14
import ArithmeticTopology.Jq3CheckedR3C15
import ArithmeticTopology.Jq3CheckedR3C16
import ArithmeticTopology.Jq3CheckedR3C17
import ArithmeticTopology.Jq3CheckedR3C18
import ArithmeticTopology.Jq3CheckedR3C19
import ArithmeticTopology.Jq3CheckedR3C20
import ArithmeticTopology.Jq3CheckedR3C21

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.Jq3Capture
open Jq3Margins ShortWordMargins Jq3Addresses

def phase (q x:ℝ):ℝ := q^3*(q-x-1/(2*q^2))

private theorem interpolate {l r y:ℝ} (hl:l≤y) (hr:y≤r) :
    ∃t:ℝ,0≤t ∧ t≤1 ∧ l+(r-l)*t=y := by
  by_cases he:l=r
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  have hw:0<r-l := by have hh:l≤r := hl.trans hr; exact sub_pos.mpr (lt_of_le_of_ne hh he)
  refine ⟨(y-l)/(r-l),div_nonneg (by linarith) hw.le,?_,?_⟩
  · exact (div_le_one hw).mpr (by linarith)
  · field_simp [hw.ne']

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C0 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C0 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C0 (12+4*(k:ℝ))+
      (upperR0C0 (12+4*(k:ℝ))-lowerR0C0 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C0 k t=x := by
    dsimp only [coordR0C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C0_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C0 k)
    (admissible_R0C0 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C1 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C1 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C1 (12+4*(k:ℝ))+
      (upperR0C1 (12+4*(k:ℝ))-lowerR0C1 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C1 k t=x := by
    dsimp only [coordR0C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C1_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C1 k)
    (admissible_R0C1 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C2 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C2 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C2 (12+4*(k:ℝ))+
      (upperR0C2 (12+4*(k:ℝ))-lowerR0C2 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C2 k t=x := by
    dsimp only [coordR0C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C2_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C2 k)
    (admissible_R0C2 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C3 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C3 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C3 (12+4*(k:ℝ))+
      (upperR0C3 (12+4*(k:ℝ))-lowerR0C3 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C3 k t=x := by
    dsimp only [coordR0C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C3_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C3 k)
    (admissible_R0C3 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C4 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C4 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C4 (12+4*(k:ℝ))+
      (upperR0C4 (12+4*(k:ℝ))-lowerR0C4 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C4 k t=x := by
    dsimp only [coordR0C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C4_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C4 k)
    (admissible_R0C4 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C5 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C5 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C5 (12+4*(k:ℝ))+
      (upperR0C5 (12+4*(k:ℝ))-lowerR0C5 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C5 k t=x := by
    dsimp only [coordR0C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C5_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C5 k)
    (admissible_R0C5 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C6 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C6 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C6 (12+4*(k:ℝ))+
      (upperR0C6 (12+4*(k:ℝ))-lowerR0C6 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C6 k t=x := by
    dsimp only [coordR0C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C6_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C6 k)
    (admissible_R0C6 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C7 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C7 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C7 (12+4*(k:ℝ))+
      (upperR0C7 (12+4*(k:ℝ))-lowerR0C7 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C7 k t=x := by
    dsimp only [coordR0C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C7_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C7 k)
    (admissible_R0C7 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C8 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C8 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C8 (12+4*(k:ℝ))+
      (upperR0C8 (12+4*(k:ℝ))-lowerR0C8 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C8 k t=x := by
    dsimp only [coordR0C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C8_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C8 k)
    (admissible_R0C8 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C9 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C9 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C9 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C9 (12+4*(k:ℝ))+
      (upperR0C9 (12+4*(k:ℝ))-lowerR0C9 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C9 k t=x := by
    dsimp only [coordR0C9]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C9_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C9 k)
    (admissible_R0C9 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C10 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C10 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C10 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C10 (12+4*(k:ℝ))+
      (upperR0C10 (12+4*(k:ℝ))-lowerR0C10 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C10 k t=x := by
    dsimp only [coordR0C10]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C10_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C10 k)
    (admissible_R0C10 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C11 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C11 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C11 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C11 (12+4*(k:ℝ))+
      (upperR0C11 (12+4*(k:ℝ))-lowerR0C11 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C11 k t=x := by
    dsimp only [coordR0C11]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C11_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C11 k)
    (admissible_R0C11 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C12 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C12 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C12 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C12 (12+4*(k:ℝ))+
      (upperR0C12 (12+4*(k:ℝ))-lowerR0C12 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C12 k t=x := by
    dsimp only [coordR0C12]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C12_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C12 k)
    (admissible_R0C12 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C13 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C13 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C13 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C13 (12+4*(k:ℝ))+
      (upperR0C13 (12+4*(k:ℝ))-lowerR0C13 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C13 k t=x := by
    dsimp only [coordR0C13]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C13_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C13 k)
    (admissible_R0C13 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C14 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C14 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C14 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C14 (12+4*(k:ℝ))+
      (upperR0C14 (12+4*(k:ℝ))-lowerR0C14 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C14 k t=x := by
    dsimp only [coordR0C14]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C14_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C14 k)
    (admissible_R0C14 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C15 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C15 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C15 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C15 (12+4*(k:ℝ))+
      (upperR0C15 (12+4*(k:ℝ))-lowerR0C15 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C15 k t=x := by
    dsimp only [coordR0C15]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C15_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C15 k)
    (admissible_R0C15 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C16 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C16 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C16 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C16 (12+4*(k:ℝ))+
      (upperR0C16 (12+4*(k:ℝ))-lowerR0C16 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C16 k t=x := by
    dsimp only [coordR0C16]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C16_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C16 k)
    (admissible_R0C16 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C17 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C17 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C17 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C17 (12+4*(k:ℝ))+
      (upperR0C17 (12+4*(k:ℝ))-lowerR0C17 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C17 k t=x := by
    dsimp only [coordR0C17]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C17_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C17 k)
    (admissible_R0C17 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R0C18 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order0 k:ℝ))
    (hl:lowerR0C18 (order0 k)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤upperR0C18 (order0 k)) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(12:ℝ)+4*k≠0 := by linarith
  have ht':lowerR0C18 (12+4*(k:ℝ))+
      (upperR0C18 (12+4*(k:ℝ))-lowerR0C18 (12+4*(k:ℝ)))*t=
      (12+4*(k:ℝ))^3*(12+4*(k:ℝ)-x-1/(2*(12+4*(k:ℝ))^2)) := by
    simpa only [phase,order0,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR0C18 k t=x := by
    dsimp only [coordR0C18]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R0C18_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order0 k)
    (by dsimp [order0]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR0C18 k)
    (admissible_R0C18 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C0 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C0 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C0 (25+4*(k:ℝ))+
      (upperR1C0 (25+4*(k:ℝ))-lowerR1C0 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C0 k t=x := by
    dsimp only [coordR1C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C0_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C0 k)
    (admissible_R1C0 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C1 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C1 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C1 (25+4*(k:ℝ))+
      (upperR1C1 (25+4*(k:ℝ))-lowerR1C1 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C1 k t=x := by
    dsimp only [coordR1C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C1_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C1 k)
    (admissible_R1C1 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C2 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C2 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C2 (25+4*(k:ℝ))+
      (upperR1C2 (25+4*(k:ℝ))-lowerR1C2 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C2 k t=x := by
    dsimp only [coordR1C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C2_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C2 k)
    (admissible_R1C2 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C3 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C3 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C3 (25+4*(k:ℝ))+
      (upperR1C3 (25+4*(k:ℝ))-lowerR1C3 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C3 k t=x := by
    dsimp only [coordR1C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C3_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C3 k)
    (admissible_R1C3 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C4 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C4 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C4 (25+4*(k:ℝ))+
      (upperR1C4 (25+4*(k:ℝ))-lowerR1C4 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C4 k t=x := by
    dsimp only [coordR1C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C4_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C4 k)
    (admissible_R1C4 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C5 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C5 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C5 (25+4*(k:ℝ))+
      (upperR1C5 (25+4*(k:ℝ))-lowerR1C5 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C5 k t=x := by
    dsimp only [coordR1C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C5_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C5 k)
    (admissible_R1C5 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C6 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C6 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C6 (25+4*(k:ℝ))+
      (upperR1C6 (25+4*(k:ℝ))-lowerR1C6 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C6 k t=x := by
    dsimp only [coordR1C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C6_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C6 k)
    (admissible_R1C6 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C7 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C7 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C7 (25+4*(k:ℝ))+
      (upperR1C7 (25+4*(k:ℝ))-lowerR1C7 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C7 k t=x := by
    dsimp only [coordR1C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C7_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C7 k)
    (admissible_R1C7 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C8 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C8 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C8 (25+4*(k:ℝ))+
      (upperR1C8 (25+4*(k:ℝ))-lowerR1C8 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C8 k t=x := by
    dsimp only [coordR1C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C8_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C8 k)
    (admissible_R1C8 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C9 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C9 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C9 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C9 (25+4*(k:ℝ))+
      (upperR1C9 (25+4*(k:ℝ))-lowerR1C9 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C9 k t=x := by
    dsimp only [coordR1C9]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C9_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C9 k)
    (admissible_R1C9 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C10 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C10 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C10 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C10 (25+4*(k:ℝ))+
      (upperR1C10 (25+4*(k:ℝ))-lowerR1C10 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C10 k t=x := by
    dsimp only [coordR1C10]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C10_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C10 k)
    (admissible_R1C10 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C11 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C11 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C11 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C11 (25+4*(k:ℝ))+
      (upperR1C11 (25+4*(k:ℝ))-lowerR1C11 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C11 k t=x := by
    dsimp only [coordR1C11]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C11_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C11 k)
    (admissible_R1C11 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C12 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C12 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C12 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C12 (25+4*(k:ℝ))+
      (upperR1C12 (25+4*(k:ℝ))-lowerR1C12 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C12 k t=x := by
    dsimp only [coordR1C12]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C12_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C12 k)
    (admissible_R1C12 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C13 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C13 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C13 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C13 (25+4*(k:ℝ))+
      (upperR1C13 (25+4*(k:ℝ))-lowerR1C13 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C13 k t=x := by
    dsimp only [coordR1C13]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C13_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C13 k)
    (admissible_R1C13 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C14 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C14 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C14 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C14 (25+4*(k:ℝ))+
      (upperR1C14 (25+4*(k:ℝ))-lowerR1C14 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C14 k t=x := by
    dsimp only [coordR1C14]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C14_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C14 k)
    (admissible_R1C14 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C15 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C15 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C15 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C15 (25+4*(k:ℝ))+
      (upperR1C15 (25+4*(k:ℝ))-lowerR1C15 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C15 k t=x := by
    dsimp only [coordR1C15]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C15_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C15 k)
    (admissible_R1C15 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C16 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C16 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C16 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C16 (25+4*(k:ℝ))+
      (upperR1C16 (25+4*(k:ℝ))-lowerR1C16 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C16 k t=x := by
    dsimp only [coordR1C16]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C16_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C16 k)
    (admissible_R1C16 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R1C17 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order1 k:ℝ))
    (hl:lowerR1C17 (order1 k)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤upperR1C17 (order1 k)) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(25:ℝ)+4*k≠0 := by linarith
  have ht':lowerR1C17 (25+4*(k:ℝ))+
      (upperR1C17 (25+4*(k:ℝ))-lowerR1C17 (25+4*(k:ℝ)))*t=
      (25+4*(k:ℝ))^3*(25+4*(k:ℝ)-x-1/(2*(25+4*(k:ℝ))^2)) := by
    simpa only [phase,order1,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR1C17 k t=x := by
    dsimp only [coordR1C17]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R1C17_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order1 k)
    (by dsimp [order1]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR1C17 k)
    (admissible_R1C17 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C0 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C0 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C0 (14+4*(k:ℝ))+
      (upperR2C0 (14+4*(k:ℝ))-lowerR2C0 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C0 k t=x := by
    dsimp only [coordR2C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C0_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C0 k)
    (admissible_R2C0 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C1 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C1 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C1 (14+4*(k:ℝ))+
      (upperR2C1 (14+4*(k:ℝ))-lowerR2C1 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C1 k t=x := by
    dsimp only [coordR2C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C1_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C1 k)
    (admissible_R2C1 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C2 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C2 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C2 (14+4*(k:ℝ))+
      (upperR2C2 (14+4*(k:ℝ))-lowerR2C2 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C2 k t=x := by
    dsimp only [coordR2C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C2_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C2 k)
    (admissible_R2C2 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C3 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C3 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C3 (14+4*(k:ℝ))+
      (upperR2C3 (14+4*(k:ℝ))-lowerR2C3 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C3 k t=x := by
    dsimp only [coordR2C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C3_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C3 k)
    (admissible_R2C3 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C4 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C4 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C4 (14+4*(k:ℝ))+
      (upperR2C4 (14+4*(k:ℝ))-lowerR2C4 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C4 k t=x := by
    dsimp only [coordR2C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C4_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C4 k)
    (admissible_R2C4 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C5 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C5 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C5 (14+4*(k:ℝ))+
      (upperR2C5 (14+4*(k:ℝ))-lowerR2C5 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C5 k t=x := by
    dsimp only [coordR2C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C5_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C5 k)
    (admissible_R2C5 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C6 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C6 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C6 (14+4*(k:ℝ))+
      (upperR2C6 (14+4*(k:ℝ))-lowerR2C6 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C6 k t=x := by
    dsimp only [coordR2C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C6_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C6 k)
    (admissible_R2C6 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C7 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C7 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C7 (14+4*(k:ℝ))+
      (upperR2C7 (14+4*(k:ℝ))-lowerR2C7 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C7 k t=x := by
    dsimp only [coordR2C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C7_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C7 k)
    (admissible_R2C7 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C8 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C8 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C8 (14+4*(k:ℝ))+
      (upperR2C8 (14+4*(k:ℝ))-lowerR2C8 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C8 k t=x := by
    dsimp only [coordR2C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C8_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C8 k)
    (admissible_R2C8 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C9 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C9 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C9 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C9 (14+4*(k:ℝ))+
      (upperR2C9 (14+4*(k:ℝ))-lowerR2C9 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C9 k t=x := by
    dsimp only [coordR2C9]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C9_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C9 k)
    (admissible_R2C9 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C10 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C10 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C10 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C10 (14+4*(k:ℝ))+
      (upperR2C10 (14+4*(k:ℝ))-lowerR2C10 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C10 k t=x := by
    dsimp only [coordR2C10]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C10_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C10 k)
    (admissible_R2C10 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C11 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C11 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C11 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C11 (14+4*(k:ℝ))+
      (upperR2C11 (14+4*(k:ℝ))-lowerR2C11 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C11 k t=x := by
    dsimp only [coordR2C11]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C11_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C11 k)
    (admissible_R2C11 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C12 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C12 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C12 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C12 (14+4*(k:ℝ))+
      (upperR2C12 (14+4*(k:ℝ))-lowerR2C12 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C12 k t=x := by
    dsimp only [coordR2C12]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C12_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C12 k)
    (admissible_R2C12 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C13 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C13 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C13 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C13 (14+4*(k:ℝ))+
      (upperR2C13 (14+4*(k:ℝ))-lowerR2C13 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C13 k t=x := by
    dsimp only [coordR2C13]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C13_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C13 k)
    (admissible_R2C13 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C14 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C14 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C14 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C14 (14+4*(k:ℝ))+
      (upperR2C14 (14+4*(k:ℝ))-lowerR2C14 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C14 k t=x := by
    dsimp only [coordR2C14]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C14_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C14 k)
    (admissible_R2C14 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C15 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C15 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C15 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C15 (14+4*(k:ℝ))+
      (upperR2C15 (14+4*(k:ℝ))-lowerR2C15 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C15 k t=x := by
    dsimp only [coordR2C15]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C15_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C15 k)
    (admissible_R2C15 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C16 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C16 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C16 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C16 (14+4*(k:ℝ))+
      (upperR2C16 (14+4*(k:ℝ))-lowerR2C16 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C16 k t=x := by
    dsimp only [coordR2C16]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C16_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C16 k)
    (admissible_R2C16 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C17 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C17 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C17 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C17 (14+4*(k:ℝ))+
      (upperR2C17 (14+4*(k:ℝ))-lowerR2C17 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C17 k t=x := by
    dsimp only [coordR2C17]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C17_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C17 k)
    (admissible_R2C17 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R2C18 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order2 k:ℝ))
    (hl:lowerR2C18 (order2 k)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤upperR2C18 (order2 k)) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(14:ℝ)+4*k≠0 := by linarith
  have ht':lowerR2C18 (14+4*(k:ℝ))+
      (upperR2C18 (14+4*(k:ℝ))-lowerR2C18 (14+4*(k:ℝ)))*t=
      (14+4*(k:ℝ))^3*(14+4*(k:ℝ)-x-1/(2*(14+4*(k:ℝ))^2)) := by
    simpa only [phase,order2,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR2C18 k t=x := by
    dsimp only [coordR2C18]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R2C18_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order2 k)
    (by dsimp [order2]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR2C18 k)
    (admissible_R2C18 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C0 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C0 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C0 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C0 (27+4*(k:ℝ))+
      (upperR3C0 (27+4*(k:ℝ))-lowerR3C0 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C0 k t=x := by
    dsimp only [coordR3C0]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C0_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C0 k)
    (admissible_R3C0 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C1 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C1 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C1 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C1 (27+4*(k:ℝ))+
      (upperR3C1 (27+4*(k:ℝ))-lowerR3C1 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C1 k t=x := by
    dsimp only [coordR3C1]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C1_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C1 k)
    (admissible_R3C1 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C2 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C2 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C2 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C2 (27+4*(k:ℝ))+
      (upperR3C2 (27+4*(k:ℝ))-lowerR3C2 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C2 k t=x := by
    dsimp only [coordR3C2]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C2_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C2 k)
    (admissible_R3C2 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C3 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C3 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C3 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C3 (27+4*(k:ℝ))+
      (upperR3C3 (27+4*(k:ℝ))-lowerR3C3 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C3 k t=x := by
    dsimp only [coordR3C3]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C3_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C3 k)
    (admissible_R3C3 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C4 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C4 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C4 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C4 (27+4*(k:ℝ))+
      (upperR3C4 (27+4*(k:ℝ))-lowerR3C4 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C4 k t=x := by
    dsimp only [coordR3C4]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C4_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C4 k)
    (admissible_R3C4 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C5 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C5 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C5 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C5 (27+4*(k:ℝ))+
      (upperR3C5 (27+4*(k:ℝ))-lowerR3C5 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C5 k t=x := by
    dsimp only [coordR3C5]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C5_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C5 k)
    (admissible_R3C5 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C6 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C6 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C6 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C6 (27+4*(k:ℝ))+
      (upperR3C6 (27+4*(k:ℝ))-lowerR3C6 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C6 k t=x := by
    dsimp only [coordR3C6]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C6_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C6 k)
    (admissible_R3C6 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C7 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C7 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C7 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C7 (27+4*(k:ℝ))+
      (upperR3C7 (27+4*(k:ℝ))-lowerR3C7 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C7 k t=x := by
    dsimp only [coordR3C7]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C7_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C7 k)
    (admissible_R3C7 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C8 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C8 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C8 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C8 (27+4*(k:ℝ))+
      (upperR3C8 (27+4*(k:ℝ))-lowerR3C8 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C8 k t=x := by
    dsimp only [coordR3C8]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C8_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C8 k)
    (admissible_R3C8 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C9 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C9 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C9 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C9 (27+4*(k:ℝ))+
      (upperR3C9 (27+4*(k:ℝ))-lowerR3C9 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C9 k t=x := by
    dsimp only [coordR3C9]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C9_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C9 k)
    (admissible_R3C9 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C10 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C10 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C10 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C10 (27+4*(k:ℝ))+
      (upperR3C10 (27+4*(k:ℝ))-lowerR3C10 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C10 k t=x := by
    dsimp only [coordR3C10]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C10_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C10 k)
    (admissible_R3C10 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C11 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C11 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C11 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C11 (27+4*(k:ℝ))+
      (upperR3C11 (27+4*(k:ℝ))-lowerR3C11 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C11 k t=x := by
    dsimp only [coordR3C11]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C11_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C11 k)
    (admissible_R3C11 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C12 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C12 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C12 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C12 (27+4*(k:ℝ))+
      (upperR3C12 (27+4*(k:ℝ))-lowerR3C12 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C12 k t=x := by
    dsimp only [coordR3C12]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C12_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C12 k)
    (admissible_R3C12 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C13 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C13 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C13 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C13 (27+4*(k:ℝ))+
      (upperR3C13 (27+4*(k:ℝ))-lowerR3C13 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C13 k t=x := by
    dsimp only [coordR3C13]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C13_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C13 k)
    (admissible_R3C13 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C14 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C14 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C14 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C14 (27+4*(k:ℝ))+
      (upperR3C14 (27+4*(k:ℝ))-lowerR3C14 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C14 k t=x := by
    dsimp only [coordR3C14]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C14_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C14 k)
    (admissible_R3C14 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C15 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C15 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C15 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C15 (27+4*(k:ℝ))+
      (upperR3C15 (27+4*(k:ℝ))-lowerR3C15 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C15 k t=x := by
    dsimp only [coordR3C15]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C15_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C15 k)
    (admissible_R3C15 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C16 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C16 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C16 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C16 (27+4*(k:ℝ))+
      (upperR3C16 (27+4*(k:ℝ))-lowerR3C16 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C16 k t=x := by
    dsimp only [coordR3C16]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C16_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C16 k)
    (admissible_R3C16 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C17 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C17 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C17 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C17 (27+4*(k:ℝ))+
      (upperR3C17 (27+4*(k:ℝ))-lowerR3C17 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C17 k t=x := by
    dsimp only [coordR3C17]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C17_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C17 k)
    (admissible_R3C17 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C18 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C18 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C18 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C18 (27+4*(k:ℝ))+
      (upperR3C18 (27+4*(k:ℝ))-lowerR3C18 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C18 k t=x := by
    dsimp only [coordR3C18]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C18_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C18 k)
    (admissible_R3C18 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C19 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C19 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C19 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C19 (27+4*(k:ℝ))+
      (upperR3C19 (27+4*(k:ℝ))-lowerR3C19 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C19 k t=x := by
    dsimp only [coordR3C19]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C19_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C19 k)
    (admissible_R3C19 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C20 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C20 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C20 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C20 (27+4*(k:ℝ))+
      (upperR3C20 (27+4*(k:ℝ))-lowerR3C20 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C20 k t=x := by
    dsimp only [coordR3C20]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C20_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C20 k)
    (admissible_R3C20 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

/-- The exact original phase cell gives actual planar core interior. -/
theorem capture_R3C21 {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x) (hxq:x<(order3 k:ℝ))
    (hl:lowerR3C21 (order3 k)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤upperR3C21 (order3 k)) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have hkR:(0:ℝ)≤k := by exact_mod_cast hk
  have hqne:(27:ℝ)+4*k≠0 := by linarith
  have ht':lowerR3C21 (27+4*(k:ℝ))+
      (upperR3C21 (27+4*(k:ℝ))-lowerR3C21 (27+4*(k:ℝ)))*t=
      (27+4*(k:ℝ))^3*(27+4*(k:ℝ)-x-1/(2*(27+4*(k:ℝ))^2)) := by
    simpa only [phase,order3,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using ht
  have he:coordR3C21 k t=x := by
    dsimp only [coordR3C21]
    rw [ht',mul_div_cancel_left₀ _ (pow_ne_zero 3 hqne)]
    ring
  have hm := R3C21_margins hk ht0 ht1
  have H := PronicTraceBridge.margins_interior (q:=order3 k)
    (by dsimp [order3]; omega) (he.symm ▸ hx) (he.symm ▸ hxq) (wordR3C21 k)
    (admissible_R3C21 hk) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [he] at H

end ArithmeticTopology.Jq3Capture
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C0
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C1
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C2
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C3
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C4
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C5
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C6
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C7
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C8
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C9
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C10
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C11
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C12
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C13
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C14
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C15
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C16
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C17
#print axioms ArithmeticTopology.Jq3Capture.capture_R0C18
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C0
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C1
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C2
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C3
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C4
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C5
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C6
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C7
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C8
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C9
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C10
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C11
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C12
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C13
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C14
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C15
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C16
#print axioms ArithmeticTopology.Jq3Capture.capture_R1C17
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C0
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C1
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C2
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C3
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C4
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C5
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C6
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C7
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C8
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C9
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C10
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C11
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C12
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C13
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C14
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C15
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C16
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C17
#print axioms ArithmeticTopology.Jq3Capture.capture_R2C18
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C0
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C1
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C2
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C3
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C4
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C5
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C6
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C7
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C8
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C9
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C10
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C11
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C12
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C13
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C14
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C15
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C16
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C17
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C18
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C19
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C20
#print axioms ArithmeticTopology.Jq3Capture.capture_R3C21
