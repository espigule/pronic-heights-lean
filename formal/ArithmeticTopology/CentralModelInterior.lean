import ArithmeticTopology.CentralCoverD4R0
import ArithmeticTopology.CentralCoverD4R1
import ArithmeticTopology.CentralCoverD4R2
import ArithmeticTopology.CentralCoverD4R3
import ArithmeticTopology.CentralCoverD5R0
import ArithmeticTopology.CentralCoverD5R1
import ArithmeticTopology.CentralCoverD5R2
import ArithmeticTopology.CentralCoverD5R3
import ArithmeticTopology.CentralCoverD6R0
import ArithmeticTopology.CentralCoverD6R1
import ArithmeticTopology.CentralCoverD6R2
import ArithmeticTopology.CentralCoverD6R3

noncomputable section
namespace ArithmeticTopology.CentralModelInterior
open PronicCentralWords

theorem depth4 {q:ℤ} {x:ℝ} {m:ℕ} (hq:96≤q)
    (hxl:(q:ℝ)-1/2≤x) (hm:4≤m)
    (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  let K:ℕ := (q/4).toNat
  have hdiv:0≤q/4 := by omega
  have hk:(K:ℤ)=q/4 := Int.toNat_of_nonneg hdiv
  have he:q%4+4*(q/4)=q := Int.emod_add_ediv q 4
  have hr0:0≤q%4 := Int.emod_nonneg q (by norm_num)
  have hr1:q%4<4 := Int.emod_lt_of_pos q (by norm_num)
  have hK:24≤K := by omega
  have hr:q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  rcases hr with hr|hr|hr|hr
  · exact CentralCover.d4_r0_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d4_r1_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d4_r2_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d4_r3_interior hK (by omega) hxl hm hTl hTr

theorem depth5 {q:ℤ} {x:ℝ} {m:ℕ} (hq:16≤q)
    (hxl:(q:ℝ)-1/2≤x) (hm:5≤m)
    (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  let K:ℕ := (q/4).toNat
  have hdiv:0≤q/4 := by omega
  have hk:(K:ℤ)=q/4 := Int.toNat_of_nonneg hdiv
  have he:q%4+4*(q/4)=q := Int.emod_add_ediv q 4
  have hr0:0≤q%4 := Int.emod_nonneg q (by norm_num)
  have hr1:q%4<4 := Int.emod_lt_of_pos q (by norm_num)
  have hK:4≤K := by omega
  have hr:q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  rcases hr with hr|hr|hr|hr
  · exact CentralCover.d5_r0_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d5_r1_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d5_r2_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d5_r3_interior hK (by omega) hxl hm hTl hTr

theorem depth6 {q:ℤ} {x:ℝ} {m:ℕ} (hq:8≤q)
    (hxl:(q:ℝ)-1/2≤x) (hm:6≤m)
    (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  let K:ℕ := (q/4).toNat
  have hdiv:0≤q/4 := by omega
  have hk:(K:ℤ)=q/4 := Int.toNat_of_nonneg hdiv
  have he:q%4+4*(q/4)=q := Int.emod_add_ediv q 4
  have hr0:0≤q%4 := Int.emod_nonneg q (by norm_num)
  have hr1:q%4<4 := Int.emod_lt_of_pos q (by norm_num)
  have hK:2≤K := by omega
  have hr:q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  rcases hr with hr|hr|hr|hr
  · exact CentralCover.d6_r0_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d6_r1_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d6_r2_interior hK (by omega) hxl hm hTl hTr
  · exact CentralCover.d6_r3_interior hK (by omega) hxl hm hTl hTr

end ArithmeticTopology.CentralModelInterior
#print axioms ArithmeticTopology.CentralModelInterior.depth4
#print axioms ArithmeticTopology.CentralModelInterior.depth5
#print axioms ArithmeticTopology.CentralModelInterior.depth6
