import ArithmeticTopology.Jq2Capture

noncomputable section
namespace ArithmeticTopology.Jq2Cover
open Jq2Margins Jq2Capture
set_option maxHeartbeats 0

/-- Exact endpoint adjacency covers the entire residual phase window. -/
theorem residue0_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order0 k:ℝ)) (hl:-(3/4:ℝ)≤phase (order0 k) x)
    (hr:phase (order0 k) x≤3/4) :
    (x:ℂ)∈interior (coreClosure (order0 k*(order0 k-1))) := by
  by_cases h0:phase (order0 k) x≤upperR0C0 (order0 k)
  · exact capture_R0C0 hk hx hxq (by simpa only [lowerR0C0,neg_div] using hl) h0
  by_cases h1:phase (order0 k) x≤upperR0C2 (order0 k)
  · exact capture_R0C2 hk hx hxq (by simpa only [lowerR0C2,upperR0C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order0 k) x≤upperR0C3 (order0 k)
  · exact capture_R0C3 hk hx hxq (by simpa only [lowerR0C3,upperR0C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order0 k) x≤upperR0C5 (order0 k)
  · exact capture_R0C5 hk hx hxq (by simpa only [lowerR0C5,upperR0C3] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order0 k) x≤upperR0C6 (order0 k)
  · exact capture_R0C6 hk hx hxq (by simpa only [lowerR0C6,upperR0C5] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order0 k) x≤upperR0C7 (order0 k)
  · exact capture_R0C7 hk hx hxq (by simpa only [lowerR0C7,upperR0C6] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order0 k) x≤upperR0C4 (order0 k)
  · exact capture_R0C4 hk hx hxq (by simpa only [lowerR0C4,upperR0C7] using (le_of_lt (lt_of_not_ge h5))) h6
  exact capture_R0C1 hk hx hxq (by simpa only [lowerR0C1,upperR0C4] using (le_of_lt (lt_of_not_ge h6))) (by simpa only [upperR0C1] using hr)

/-- Exact endpoint adjacency covers the entire residual phase window. -/
theorem residue1_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order1 k:ℝ)) (hl:-(3/4:ℝ)≤phase (order1 k) x)
    (hr:phase (order1 k) x≤3/4) :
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
  by_cases h5:phase (order1 k) x≤upperR1C8 (order1 k)
  · exact capture_R1C8 hk hx hxq (by simpa only [lowerR1C8,upperR1C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order1 k) x≤upperR1C4 (order1 k)
  · exact capture_R1C4 hk hx hxq (by simpa only [lowerR1C4,upperR1C8] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order1 k) x≤upperR1C5 (order1 k)
  · exact capture_R1C5 hk hx hxq (by simpa only [lowerR1C5,upperR1C4] using (le_of_lt (lt_of_not_ge h6))) h7
  exact capture_R1C1 hk hx hxq (by simpa only [lowerR1C1,upperR1C5] using (le_of_lt (lt_of_not_ge h7))) (by simpa only [upperR1C1] using hr)

/-- Exact endpoint adjacency covers the entire residual phase window. -/
theorem residue2_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order2 k:ℝ)) (hl:-(3/4:ℝ)≤phase (order2 k) x)
    (hr:phase (order2 k) x≤3/4) :
    (x:ℂ)∈interior (coreClosure (order2 k*(order2 k-1))) := by
  by_cases h0:phase (order2 k) x≤upperR2C0 (order2 k)
  · exact capture_R2C0 hk hx hxq (by simpa only [lowerR2C0,neg_div] using hl) h0
  by_cases h1:phase (order2 k) x≤upperR2C2 (order2 k)
  · exact capture_R2C2 hk hx hxq (by simpa only [lowerR2C2,upperR2C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order2 k) x≤upperR2C5 (order2 k)
  · exact capture_R2C5 hk hx hxq (by simpa only [lowerR2C5,upperR2C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order2 k) x≤upperR2C6 (order2 k)
  · exact capture_R2C6 hk hx hxq (by simpa only [lowerR2C6,upperR2C5] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order2 k) x≤upperR2C7 (order2 k)
  · exact capture_R2C7 hk hx hxq (by simpa only [lowerR2C7,upperR2C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order2 k) x≤upperR2C3 (order2 k)
  · exact capture_R2C3 hk hx hxq (by simpa only [lowerR2C3,upperR2C7] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order2 k) x≤upperR2C4 (order2 k)
  · exact capture_R2C4 hk hx hxq (by simpa only [lowerR2C4,upperR2C3] using (le_of_lt (lt_of_not_ge h5))) h6
  exact capture_R2C1 hk hx hxq (by simpa only [lowerR2C1,upperR2C4] using (le_of_lt (lt_of_not_ge h6))) (by simpa only [upperR2C1] using hr)

/-- Exact endpoint adjacency covers the entire residual phase window. -/
theorem residue3_cover {k:ℤ} {x:ℝ} (hk:0≤k) (hx:1<x)
    (hxq:x<(order3 k:ℝ)) (hl:-(3/4:ℝ)≤phase (order3 k) x)
    (hr:phase (order3 k) x≤3/4) :
    (x:ℂ)∈interior (coreClosure (order3 k*(order3 k-1))) := by
  by_cases h0:phase (order3 k) x≤upperR3C0 (order3 k)
  · exact capture_R3C0 hk hx hxq (by simpa only [lowerR3C0,neg_div] using hl) h0
  by_cases h1:phase (order3 k) x≤upperR3C2 (order3 k)
  · exact capture_R3C2 hk hx hxq (by simpa only [lowerR3C2,upperR3C0] using (le_of_lt (lt_of_not_ge h0))) h1
  by_cases h2:phase (order3 k) x≤upperR3C5 (order3 k)
  · exact capture_R3C5 hk hx hxq (by simpa only [lowerR3C5,upperR3C2] using (le_of_lt (lt_of_not_ge h1))) h2
  by_cases h3:phase (order3 k) x≤upperR3C6 (order3 k)
  · exact capture_R3C6 hk hx hxq (by simpa only [lowerR3C6,upperR3C5] using (le_of_lt (lt_of_not_ge h2))) h3
  by_cases h4:phase (order3 k) x≤upperR3C3 (order3 k)
  · exact capture_R3C3 hk hx hxq (by simpa only [lowerR3C3,upperR3C6] using (le_of_lt (lt_of_not_ge h3))) h4
  by_cases h5:phase (order3 k) x≤upperR3C7 (order3 k)
  · exact capture_R3C7 hk hx hxq (by simpa only [lowerR3C7,upperR3C3] using (le_of_lt (lt_of_not_ge h4))) h5
  by_cases h6:phase (order3 k) x≤upperR3C8 (order3 k)
  · exact capture_R3C8 hk hx hxq (by simpa only [lowerR3C8,upperR3C7] using (le_of_lt (lt_of_not_ge h5))) h6
  by_cases h7:phase (order3 k) x≤upperR3C9 (order3 k)
  · exact capture_R3C9 hk hx hxq (by simpa only [lowerR3C9,upperR3C8] using (le_of_lt (lt_of_not_ge h6))) h7
  by_cases h8:phase (order3 k) x≤upperR3C4 (order3 k)
  · exact capture_R3C4 hk hx hxq (by simpa only [lowerR3C4,upperR3C9] using (le_of_lt (lt_of_not_ge h7))) h8
  exact capture_R3C1 hk hx hxq (by simpa only [lowerR3C1,upperR3C4] using (le_of_lt (lt_of_not_ge h8))) (by simpa only [upperR3C1] using hr)

/-- All integer orders q>=44: no finite-q residual audit is assumed. -/
theorem residual_window {q:ℤ} {x:ℝ} (hq:44≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:-(3/4:ℝ)≤phase q x) (hr:phase q x≤3/4) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  let k:ℤ:=q/4-11
  have hk:0≤k := by dsimp [k]; omega
  have hm:q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  rcases hm with hm|hm|hm|hm
  · have he:order0 k=q := by dsimp [order0,k]; omega
    exact he ▸ residue0_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hl) (he.symm ▸ hr)
  · have he:order1 k=q := by dsimp [order1,k]; omega
    exact he ▸ residue1_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hl) (he.symm ▸ hr)
  · have he:order2 k=q := by dsimp [order2,k]; omega
    exact he ▸ residue2_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hl) (he.symm ▸ hr)
  · have he:order3 k=q := by dsimp [order3,k]; omega
    exact he ▸ residue3_cover hk hx (he.symm ▸ hxq) (he.symm ▸ hl) (he.symm ▸ hr)

end ArithmeticTopology.Jq2Cover
#print axioms ArithmeticTopology.Jq2Cover.residue0_cover
#print axioms ArithmeticTopology.Jq2Cover.residue1_cover
#print axioms ArithmeticTopology.Jq2Cover.residue2_cover
#print axioms ArithmeticTopology.Jq2Cover.residue3_cover
#print axioms ArithmeticTopology.Jq2Cover.residual_window
