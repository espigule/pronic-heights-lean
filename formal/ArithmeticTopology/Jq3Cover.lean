import ArithmeticTopology.Jq3Capture
import ArithmeticTopology.CompactResidualFinite

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.Jq3Cover
open Jq3Margins Jq3Capture

theorem residue0_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order0 k:ℝ)) (hl:-(1/3:ℝ)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤1/2) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  by_cases h0:phase (order0 k) x≤upperR0C0 (order0 k)
  · exact capture_R0C0 hk hx hxq (by simpa only [lowerR0C0,neg_div] using hl) h0
  by_cases h1:phase (order0 k) x≤upperR0C2 (order0 k)
  · exact capture_R0C2 hk hx hxq (by simpa only [lowerR0C2,upperR0C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order0 k) x≤upperR0C3 (order0 k)
  · exact capture_R0C3 hk hx hxq (by simpa only [lowerR0C3,upperR0C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order0 k) x≤upperR0C6 (order0 k)
  · exact capture_R0C6 hk hx hxq (by simpa only [lowerR0C6,upperR0C3] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order0 k) x≤upperR0C7 (order0 k)
  · exact capture_R0C7 hk hx hxq (by simpa only [lowerR0C7,upperR0C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order0 k) x≤upperR0C9 (order0 k)
  · exact capture_R0C9 hk hx hxq (by simpa only [lowerR0C9,upperR0C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order0 k) x≤upperR0C10 (order0 k)
  · exact capture_R0C10 hk hx hxq (by simpa only [lowerR0C10,upperR0C9] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order0 k) x≤upperR0C11 (order0 k)
  · exact capture_R0C11 hk hx hxq (by simpa only [lowerR0C11,upperR0C10] using (le_of_lt (lt_of_not_ge h6))) h7
  by_cases h8:phase (order0 k) x≤upperR0C12 (order0 k)
  · exact capture_R0C12 hk hx hxq (by simpa only [lowerR0C12,upperR0C11] using (le_of_lt (lt_of_not_ge h7))) h8
  by_cases h9:phase (order0 k) x≤upperR0C13 (order0 k)
  · exact capture_R0C13 hk hx hxq (by simpa only [lowerR0C13,upperR0C12] using (le_of_lt (lt_of_not_ge h8))) h9
  by_cases h10:phase (order0 k) x≤upperR0C16 (order0 k)
  · exact capture_R0C16 hk hx hxq (by simpa only [lowerR0C16,upperR0C13] using (le_of_lt (lt_of_not_ge h9))) h10
  by_cases h11:phase (order0 k) x≤upperR0C17 (order0 k)
  · exact capture_R0C17 hk hx hxq (by simpa only [lowerR0C17,upperR0C16] using (le_of_lt (lt_of_not_ge h10))) h11
  by_cases h12:phase (order0 k) x≤upperR0C18 (order0 k)
  · exact capture_R0C18 hk hx hxq (by simpa only [lowerR0C18,upperR0C17] using (le_of_lt (lt_of_not_ge h11))) h12
  by_cases h13:phase (order0 k) x≤upperR0C14 (order0 k)
  · exact capture_R0C14 hk hx hxq (by simpa only [lowerR0C14,upperR0C18] using (le_of_lt (lt_of_not_ge h12))) h13
  by_cases h14:phase (order0 k) x≤upperR0C15 (order0 k)
  · exact capture_R0C15 hk hx hxq (by simpa only [lowerR0C15,upperR0C14] using (le_of_lt (lt_of_not_ge h13))) h14
  by_cases h15:phase (order0 k) x≤upperR0C8 (order0 k)
  · exact capture_R0C8 hk hx hxq (by simpa only [lowerR0C8,upperR0C15] using (le_of_lt (lt_of_not_ge h14))) h15
  by_cases h16:phase (order0 k) x≤upperR0C4 (order0 k)
  · exact capture_R0C4 hk hx hxq (by simpa only [lowerR0C4,upperR0C8] using (le_of_lt (lt_of_not_ge h15))) h16
  by_cases h17:phase (order0 k) x≤upperR0C5 (order0 k)
  · exact capture_R0C5 hk hx hxq (by simpa only [lowerR0C5,upperR0C4] using (le_of_lt (lt_of_not_ge h16))) h17
  exact capture_R0C1 hk hx hxq (by simpa only [lowerR0C1,upperR0C5] using (le_of_lt (lt_of_not_ge h17))) (by simpa only [upperR0C1] using hr)

theorem residue1_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order1 k:ℝ)) (hl:-(1/3:ℝ)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤1/2) :
    (x:ℂ)∈interior (coreClosure (order1 k*(order1 k-1))) := by
  by_cases h0:phase (order1 k) x≤upperR1C0 (order1 k)
  · exact capture_R1C0 hk hx hxq (by simpa only [lowerR1C0,neg_div] using hl) h0
  by_cases h1:phase (order1 k) x≤upperR1C2 (order1 k)
  · exact capture_R1C2 hk hx hxq (by simpa only [lowerR1C2,upperR1C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order1 k) x≤upperR1C3 (order1 k)
  · exact capture_R1C3 hk hx hxq (by simpa only [lowerR1C3,upperR1C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order1 k) x≤upperR1C6 (order1 k)
  · exact capture_R1C6 hk hx hxq (by simpa only [lowerR1C6,upperR1C3] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order1 k) x≤upperR1C7 (order1 k)
  · exact capture_R1C7 hk hx hxq (by simpa only [lowerR1C7,upperR1C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order1 k) x≤upperR1C9 (order1 k)
  · exact capture_R1C9 hk hx hxq (by simpa only [lowerR1C9,upperR1C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order1 k) x≤upperR1C10 (order1 k)
  · exact capture_R1C10 hk hx hxq (by simpa only [lowerR1C10,upperR1C9] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order1 k) x≤upperR1C11 (order1 k)
  · exact capture_R1C11 hk hx hxq (by simpa only [lowerR1C11,upperR1C10] using (le_of_lt (lt_of_not_ge h6))) h7
  by_cases h8:phase (order1 k) x≤upperR1C12 (order1 k)
  · exact capture_R1C12 hk hx hxq (by simpa only [lowerR1C12,upperR1C11] using (le_of_lt (lt_of_not_ge h7))) h8
  by_cases h9:phase (order1 k) x≤upperR1C15 (order1 k)
  · exact capture_R1C15 hk hx hxq (by simpa only [lowerR1C15,upperR1C12] using (le_of_lt (lt_of_not_ge h8))) h9
  by_cases h10:phase (order1 k) x≤upperR1C16 (order1 k)
  · exact capture_R1C16 hk hx hxq (by simpa only [lowerR1C16,upperR1C15] using (le_of_lt (lt_of_not_ge h9))) h10
  by_cases h11:phase (order1 k) x≤upperR1C17 (order1 k)
  · exact capture_R1C17 hk hx hxq (by simpa only [lowerR1C17,upperR1C16] using (le_of_lt (lt_of_not_ge h10))) h11
  by_cases h12:phase (order1 k) x≤upperR1C13 (order1 k)
  · exact capture_R1C13 hk hx hxq (by simpa only [lowerR1C13,upperR1C17] using (le_of_lt (lt_of_not_ge h11))) h12
  by_cases h13:phase (order1 k) x≤upperR1C14 (order1 k)
  · exact capture_R1C14 hk hx hxq (by simpa only [lowerR1C14,upperR1C13] using (le_of_lt (lt_of_not_ge h12))) h13
  by_cases h14:phase (order1 k) x≤upperR1C8 (order1 k)
  · exact capture_R1C8 hk hx hxq (by simpa only [lowerR1C8,upperR1C14] using (le_of_lt (lt_of_not_ge h13))) h14
  by_cases h15:phase (order1 k) x≤upperR1C4 (order1 k)
  · exact capture_R1C4 hk hx hxq (by simpa only [lowerR1C4,upperR1C8] using (le_of_lt (lt_of_not_ge h14))) h15
  by_cases h16:phase (order1 k) x≤upperR1C5 (order1 k)
  · exact capture_R1C5 hk hx hxq (by simpa only [lowerR1C5,upperR1C4] using (le_of_lt (lt_of_not_ge h15))) h16
  exact capture_R1C1 hk hx hxq (by simpa only [lowerR1C1,upperR1C5] using (le_of_lt (lt_of_not_ge h16))) (by simpa only [upperR1C1] using hr)

theorem residue2_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order2 k:ℝ)) (hl:-(1/3:ℝ)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤1/2) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  by_cases h0:phase (order2 k) x≤upperR2C0 (order2 k)
  · exact capture_R2C0 hk hx hxq (by simpa only [lowerR2C0,neg_div] using hl) h0
  by_cases h1:phase (order2 k) x≤upperR2C2 (order2 k)
  · exact capture_R2C2 hk hx hxq (by simpa only [lowerR2C2,upperR2C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order2 k) x≤upperR2C3 (order2 k)
  · exact capture_R2C3 hk hx hxq (by simpa only [lowerR2C3,upperR2C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order2 k) x≤upperR2C6 (order2 k)
  · exact capture_R2C6 hk hx hxq (by simpa only [lowerR2C6,upperR2C3] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order2 k) x≤upperR2C7 (order2 k)
  · exact capture_R2C7 hk hx hxq (by simpa only [lowerR2C7,upperR2C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order2 k) x≤upperR2C9 (order2 k)
  · exact capture_R2C9 hk hx hxq (by simpa only [lowerR2C9,upperR2C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order2 k) x≤upperR2C10 (order2 k)
  · exact capture_R2C10 hk hx hxq (by simpa only [lowerR2C10,upperR2C9] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order2 k) x≤upperR2C11 (order2 k)
  · exact capture_R2C11 hk hx hxq (by simpa only [lowerR2C11,upperR2C10] using (le_of_lt (lt_of_not_ge h6))) h7
  by_cases h8:phase (order2 k) x≤upperR2C12 (order2 k)
  · exact capture_R2C12 hk hx hxq (by simpa only [lowerR2C12,upperR2C11] using (le_of_lt (lt_of_not_ge h7))) h8
  by_cases h9:phase (order2 k) x≤upperR2C13 (order2 k)
  · exact capture_R2C13 hk hx hxq (by simpa only [lowerR2C13,upperR2C12] using (le_of_lt (lt_of_not_ge h8))) h9
  by_cases h10:phase (order2 k) x≤upperR2C16 (order2 k)
  · exact capture_R2C16 hk hx hxq (by simpa only [lowerR2C16,upperR2C13] using (le_of_lt (lt_of_not_ge h9))) h10
  by_cases h11:phase (order2 k) x≤upperR2C17 (order2 k)
  · exact capture_R2C17 hk hx hxq (by simpa only [lowerR2C17,upperR2C16] using (le_of_lt (lt_of_not_ge h10))) h11
  by_cases h12:phase (order2 k) x≤upperR2C18 (order2 k)
  · exact capture_R2C18 hk hx hxq (by simpa only [lowerR2C18,upperR2C17] using (le_of_lt (lt_of_not_ge h11))) h12
  by_cases h13:phase (order2 k) x≤upperR2C14 (order2 k)
  · exact capture_R2C14 hk hx hxq (by simpa only [lowerR2C14,upperR2C18] using (le_of_lt (lt_of_not_ge h12))) h13
  by_cases h14:phase (order2 k) x≤upperR2C15 (order2 k)
  · exact capture_R2C15 hk hx hxq (by simpa only [lowerR2C15,upperR2C14] using (le_of_lt (lt_of_not_ge h13))) h14
  by_cases h15:phase (order2 k) x≤upperR2C8 (order2 k)
  · exact capture_R2C8 hk hx hxq (by simpa only [lowerR2C8,upperR2C15] using (le_of_lt (lt_of_not_ge h14))) h15
  by_cases h16:phase (order2 k) x≤upperR2C4 (order2 k)
  · exact capture_R2C4 hk hx hxq (by simpa only [lowerR2C4,upperR2C8] using (le_of_lt (lt_of_not_ge h15))) h16
  by_cases h17:phase (order2 k) x≤upperR2C5 (order2 k)
  · exact capture_R2C5 hk hx hxq (by simpa only [lowerR2C5,upperR2C4] using (le_of_lt (lt_of_not_ge h16))) h17
  exact capture_R2C1 hk hx hxq (by simpa only [lowerR2C1,upperR2C5] using (le_of_lt (lt_of_not_ge h17))) (by simpa only [upperR2C1] using hr)

theorem residue3_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order3 k:ℝ)) (hl:-(1/3:ℝ)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤1/2) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  by_cases h0:phase (order3 k) x≤upperR3C0 (order3 k)
  · exact capture_R3C0 hk hx hxq (by simpa only [lowerR3C0,neg_div] using hl) h0
  by_cases h1:phase (order3 k) x≤upperR3C2 (order3 k)
  · exact capture_R3C2 hk hx hxq (by simpa only [lowerR3C2,upperR3C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order3 k) x≤upperR3C3 (order3 k)
  · exact capture_R3C3 hk hx hxq (by simpa only [lowerR3C3,upperR3C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order3 k) x≤upperR3C6 (order3 k)
  · exact capture_R3C6 hk hx hxq (by simpa only [lowerR3C6,upperR3C3] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order3 k) x≤upperR3C7 (order3 k)
  · exact capture_R3C7 hk hx hxq (by simpa only [lowerR3C7,upperR3C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order3 k) x≤upperR3C9 (order3 k)
  · exact capture_R3C9 hk hx hxq (by simpa only [lowerR3C9,upperR3C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order3 k) x≤upperR3C10 (order3 k)
  · exact capture_R3C10 hk hx hxq (by simpa only [lowerR3C10,upperR3C9] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order3 k) x≤upperR3C11 (order3 k)
  · exact capture_R3C11 hk hx hxq (by simpa only [lowerR3C11,upperR3C10] using (le_of_lt (lt_of_not_ge h6))) h7
  by_cases h8:phase (order3 k) x≤upperR3C12 (order3 k)
  · exact capture_R3C12 hk hx hxq (by simpa only [lowerR3C12,upperR3C11] using (le_of_lt (lt_of_not_ge h7))) h8
  by_cases h9:phase (order3 k) x≤upperR3C13 (order3 k)
  · exact capture_R3C13 hk hx hxq (by simpa only [lowerR3C13,upperR3C12] using (le_of_lt (lt_of_not_ge h8))) h9
  by_cases h10:phase (order3 k) x≤upperR3C16 (order3 k)
  · exact capture_R3C16 hk hx hxq (by simpa only [lowerR3C16,upperR3C13] using (le_of_lt (lt_of_not_ge h9))) h10
  by_cases h11:phase (order3 k) x≤upperR3C17 (order3 k)
  · exact capture_R3C17 hk hx hxq (by simpa only [lowerR3C17,upperR3C16] using (le_of_lt (lt_of_not_ge h10))) h11
  by_cases h12:phase (order3 k) x≤upperR3C14 (order3 k)
  · exact capture_R3C14 hk hx hxq (by simpa only [lowerR3C14,upperR3C17] using (le_of_lt (lt_of_not_ge h11))) h12
  by_cases h13:phase (order3 k) x≤upperR3C18 (order3 k)
  · exact capture_R3C18 hk hx hxq (by simpa only [lowerR3C18,upperR3C14] using (le_of_lt (lt_of_not_ge h12))) h13
  by_cases h14:phase (order3 k) x≤upperR3C19 (order3 k)
  · exact capture_R3C19 hk hx hxq (by simpa only [lowerR3C19,upperR3C18] using (le_of_lt (lt_of_not_ge h13))) h14
  by_cases h15:phase (order3 k) x≤upperR3C20 (order3 k)
  · exact capture_R3C20 hk hx hxq (by simpa only [lowerR3C20,upperR3C19] using (le_of_lt (lt_of_not_ge h14))) h15
  by_cases h16:phase (order3 k) x≤upperR3C21 (order3 k)
  · exact capture_R3C21 hk hx hxq (by simpa only [lowerR3C21,upperR3C20] using (le_of_lt (lt_of_not_ge h15))) h16
  by_cases h17:phase (order3 k) x≤upperR3C15 (order3 k)
  · exact capture_R3C15 hk hx hxq (by simpa only [lowerR3C15,upperR3C21] using (le_of_lt (lt_of_not_ge h16))) h17
  by_cases h18:phase (order3 k) x≤upperR3C8 (order3 k)
  · exact capture_R3C8 hk hx hxq (by simpa only [lowerR3C8,upperR3C15] using (le_of_lt (lt_of_not_ge h17))) h18
  by_cases h19:phase (order3 k) x≤upperR3C4 (order3 k)
  · exact capture_R3C4 hk hx hxq (by simpa only [lowerR3C4,upperR3C8] using (le_of_lt (lt_of_not_ge h18))) h19
  by_cases h20:phase (order3 k) x≤upperR3C5 (order3 k)
  · exact capture_R3C5 hk hx hxq (by simpa only [lowerR3C5,upperR3C4] using (le_of_lt (lt_of_not_ge h19))) h20
  exact capture_R3C1 hk hx hxq (by simpa only [lowerR3C1,upperR3C5] using (le_of_lt (lt_of_not_ge h20))) (by simpa only [upperR3C1] using hr)

/-- The full third residual interval for every integer orderq≥4. -/
theorem residual_window {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:(q:ℝ)-1/(2*q^2)-1/(2*q^3)≤x)
    (hr:x≤(q:ℝ)-1/(2*q^2)+1/(3*q^3)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqr:(0:ℝ)<q := by exact_mod_cast (show (0:ℤ)<q by omega)
  have hq3:(0:ℝ)<(q:ℝ)^3 := by positivity
  have hqne:(q:ℝ)≠0 := ne_of_gt hqr
  have hpl:-(1/3:ℝ)≤phase q x := by
    have he:((q:ℝ)-1/(2*q^2)+1/(3*q^3)-x)*q^3=phase q x+1/3 := by
      unfold phase
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hq3.le]
  have hpr:phase q x≤1/2 := by
    have he:(x-((q:ℝ)-1/(2*q^2)-1/(2*q^3)))*q^3=1/2-phase q x := by
      unfold phase
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hq3.le]
  have hm:q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  rcases hm with hm|hm|hm|hm
  · by_cases hb:12≤q
    · let k:ℤ:=q/4-3
      have hk:0≤k := by dsimp [k]; omega
      have he:order0 k=q := by dsimp [order0,k]; omega
      exact he ▸ residue0_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hpl) (he.symm ▸ hpr)
    · apply CompactResidualFinite.jq3 ?_ hl hr
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · by_cases hb:25≤q
    · let k:ℤ:=q/4-6
      have hk:0≤k := by dsimp [k]; omega
      have he:order1 k=q := by dsimp [order1,k]; omega
      exact he ▸ residue1_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hpl) (he.symm ▸ hpr)
    · apply CompactResidualFinite.jq3 ?_ hl hr
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · by_cases hb:14≤q
    · let k:ℤ:=q/4-3
      have hk:0≤k := by dsimp [k]; omega
      have he:order2 k=q := by dsimp [order2,k]; omega
      exact he ▸ residue2_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hpl) (he.symm ▸ hpr)
    · apply CompactResidualFinite.jq3 ?_ hl hr
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · by_cases hb:27≤q
    · let k:ℤ:=q/4-6
      have hk:0≤k := by dsimp [k]; omega
      have he:order3 k=q := by dsimp [order3,k]; omega
      exact he ▸ residue3_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hpl) (he.symm ▸ hpr)
    · apply CompactResidualFinite.jq3 ?_ hl hr
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega

end ArithmeticTopology.Jq3Cover
#print axioms ArithmeticTopology.Jq3Cover.residue0_cover
#print axioms ArithmeticTopology.Jq3Cover.residue1_cover
#print axioms ArithmeticTopology.Jq3Cover.residue2_cover
#print axioms ArithmeticTopology.Jq3Cover.residue3_cover
#print axioms ArithmeticTopology.Jq3Cover.residual_window
