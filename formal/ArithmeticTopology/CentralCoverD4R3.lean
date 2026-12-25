import ArithmeticTopology.CentralGuardsD4R3
import ArithmeticTopology.CentralChainCapture
import ArithmeticTopology.CentralFinitePaths
import ArithmeticTopology.CentralPhiLinks
import ArithmeticTopology.JoinedCellChains

noncomputable section
set_option maxHeartbeats 0
namespace ArithmeticTopology.CentralCover
open PronicFixedCells PronicCentralCells CentralGuardCells CentralGuards CentralFinitePaths
open StrictCellChains PronicCentralWords

theorem d4_r3_interior {q:ℤ} {K:ℕ} {x:ℝ} {m:ℕ}
    (hK:24≤K) (horder:q=4*(K:ℤ)+3) (hxl:(q:ℝ)-1/2≤x)
    (hm:4≤m) (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hq:8≤q := by omega
  have hqR:(99:ℝ)≤q := by exact_mod_cast (show 99≤q by omega)
  have hordR:(q:ℝ)=4*(K:ℝ)+3 := by exact_mod_cast horder
  let left : ℕ→Cell := fun i=>Phi q (i:ℝ) [] (etaPhi q 4)
  let last : ℝ := ((q:ℝ)-3)/4-2
  have hfirst : Linked q (Phi q 0 [] (etaPhi q 4)) (Phi q 1 [] (etaPhi q 4)) := by
    have h00:=d4_r3_first_0_0 hqR
    have h01:=d4_r3_first_0_1 hqR
    have h10:=d4_r3_first_1_0 hqR
    have h11:=d4_r3_first_1_1 hqR
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hlastRaw : Linked q (Phi q last [] (etaPhi q 4)) (r3c0 q 4) := by
    have h00:=d4_r3_last_0_0 hqR
    have h01:=d4_r3_last_0_1 hqR
    have h10:=d4_r3_last_1_0 hqR
    have h11:=d4_r3_last_1_1 hqR
    have he:last=((-11/4:ℝ)+(1/4:ℝ)*(q:ℝ)) := by dsimp [last]; ring
    rw [he]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have helast:Phi q (last+1) [] (etaPhi q 4)=r3c0 q 4 := by
    unfold r3c0
    congr 1
    dsimp [last]
    ring
  have hlast:Linked q (Phi q last [] (etaPhi q 4)) (Phi q (last+1) [] (etaPhi q 4)) := by
    rw [helast]
    exact hlastRaw
  have hleft : ∀i,i+1<K→Linked q (left i) (left (i+1)) := by
    intro i hi
    have hiR:(i:ℝ)+1<(K:ℝ) := by exact_mod_cast hi
    have hbound:(i:ℝ)≤last := by
      have hiR2:(i:ℝ)+2≤(K:ℝ) := by exact_mod_cast (show i+2≤K by omega)
      dsimp [last]
      linarith
    simpa only [left,Nat.cast_add,Nat.cast_one] using
      CentralPhiLinks.translated_links hfirst hlast (Nat.cast_nonneg i) hbound
  have hf:LowerReady q (left 0) (T q x m) := by
    have hv:=d4_r3_start_0 hqR
    have hs:=d4_r3_start_1 hqR
    exact ⟨by dsimp [left]; norm_num only [Nat.cast_zero]; linarith,
      by dsimp [left]; norm_num only [Nat.cast_zero]; linarith⟩
  have he:UpperReady q (right3 q 4 8) (T q x m) := by
    have hv:=d4_r3_finish_0 hqR
    have hs:=d4_r3_finish_1 hqR
    exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
  have hright:∀i<8,Linked q (right3 q 4 i) (right3 q 4 (i+1)) := by
    intro i hi
    have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h00:=d4_r3_link0_0_0 hqR
      have h01:=d4_r3_link0_0_1 hqR
      have h10:=d4_r3_link0_1_0 hqR
      have h11:=d4_r3_link0_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link1_0_0 hqR
      have h01:=d4_r3_link1_0_1 hqR
      have h10:=d4_r3_link1_1_0 hqR
      have h11:=d4_r3_link1_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link2_0_0 hqR
      have h01:=d4_r3_link2_0_1 hqR
      have h10:=d4_r3_link2_1_0 hqR
      have h11:=d4_r3_link2_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link3_0_0 hqR
      have h01:=d4_r3_link3_0_1 hqR
      have h10:=d4_r3_link3_1_0 hqR
      have h11:=d4_r3_link3_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link4_0_0 hqR
      have h01:=d4_r3_link4_0_1 hqR
      have h10:=d4_r3_link4_1_0 hqR
      have h11:=d4_r3_link4_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link5_0_0 hqR
      have h01:=d4_r3_link5_0_1 hqR
      have h10:=d4_r3_link5_1_0 hqR
      have h11:=d4_r3_link5_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link6_0_0 hqR
      have h01:=d4_r3_link6_0_1 hqR
      have h10:=d4_r3_link6_1_0 hqR
      have h11:=d4_r3_link6_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
    · have h00:=d4_r3_link7_0_0 hqR
      have h01:=d4_r3_link7_0_1 hqR
      have h10:=d4_r3_link7_1_0 hqR
      have h11:=d4_r3_link7_1_1 hqR
      exact ⟨by dsimp [right3]; linarith,by dsimp [right3]; linarith,
        by dsimp [right3]; linarith,by dsimp [right3]; linarith⟩
  have hjoin:left (K-1)=right3 q 4 0 := by
    have hk:((K-1:ℕ):ℝ)=((q:ℝ)-3)/4-1 := by
      rw [Nat.cast_sub (by omega : 1≤K),Nat.cast_one]
      linarith
    dsimp [left,right3,r3c0]
    congr 1
    rw [hk]
    ring
  rcases JoinedCellChains.cover left (right3 q 4) (by omega : 0<K)
    (by norm_num : 0<8) hjoin hf he hleft hright with ⟨i,hi,hc⟩|⟨i,hi,hc⟩
  · apply PronicCentralCapture.Phi_cell_interior hq (k:=(i:ℤ)) (by omega)
      (by omega) hxl (by omega : 4≤m) (by norm_num : 2≤4) hm hTl hTr []
      (by norm_num) (by simp)
    simpa only [left,List.map_nil,Int.cast_natCast] using hc
  · have hmem:right3 q 4 i∈chain3 q 4 := by
      interval_cases i <;> simp [right3,chain3]
    exact CentralChainCapture.residue3_interior (by exact_mod_cast (show 2≤K by omega))
      horder hxl (by omega) (by norm_num) hm hTl hTr hmem hc

end ArithmeticTopology.CentralCover
#print axioms ArithmeticTopology.CentralCover.d4_r3_interior
