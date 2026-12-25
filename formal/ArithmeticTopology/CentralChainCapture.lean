import ArithmeticTopology.CentralGuardCells
import ArithmeticTopology.PronicCentralCapture

noncomputable section
set_option maxHeartbeats 0
namespace ArithmeticTopology.CentralChainCapture
open PronicFixedCells PronicCentralCells CentralGuardCells PronicParabolicWords PronicCentralWords

theorem residue0_interior {q K:ℤ} {x:ℝ} {m n:ℕ}
    (hK:2≤K) (horder:q=4*K+0) (hxl:(q:ℝ)-1/2≤x) (hm:4≤m)
    (hn:2≤n) (hnm:n≤m) (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0)
    {c:Cell} (hc:c∈chain0 q n) (hi:Inside q c (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hq:8≤q := by omega
  simp only [chain0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have hk : (-1 + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r0c0 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r0c0,ds,List.map_cons,List.map_nil]
      rw [hk]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(2 + (-9 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (2 + ((-5/4:ℝ) * (q:ℝ)) + ((q:ℝ) * (-1 + (q:ℝ))))=(((2 + (-9 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : (-1 + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r0c1 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r0c1,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(1 + (-9 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (1 + ((-5/4:ℝ) * (q:ℝ)) + ((q:ℝ) * (-1 + (q:ℝ))))=(((1 + (-9 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : (-1 + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r0c2 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r0c2,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(-2 + (-16 * (K)^2) + (11 * K)),(-2 + (-16 * (K)^2) + (11 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (-2 + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-2 + (-16 * (K)^2) + (11 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : (-2 + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-2 + (-16 * (K)^2) + (11 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r0c3 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r0c3,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(-2 + (-16 * (K)^2) + (11 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (-2 + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-2 + (-16 * (K)^2) + (11 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r0c4 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r0c4,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have he : r0c5 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r0c5,ds,List.map_cons,List.map_nil]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi

theorem residue1_interior {q K:ℤ} {x:ℝ} {m n:ℕ}
    (hK:2≤K) (horder:q=4*K+1) (hxl:(q:ℝ)-1/2≤x) (hm:4≤m)
    (hn:2≤n) (hnm:n≤m) (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0)
    {c:Cell} (hc:c∈chain1 q n) (hi:Inside q c (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hq:8≤q := by omega
  simp only [chain1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have hk : ((-5/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r1c0 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r1c0,ds,List.map_cons,List.map_nil]
      rw [hk]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-2 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((3/2:ℝ) + ((-3/2:ℝ) * (q:ℝ)) + ((q:ℝ) * (-1 + (q:ℝ))))=((((-2 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-5/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r1c1 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r1c1,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (3 * K)),((-16 * (K)^2) + (2 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-7/4:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (3 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : ((1/2:ℝ) + ((-1/2:ℝ) * (q:ℝ)) + (-1 * (-1 + (q:ℝ)) * (-2 + (q:ℝ))))=((((-16 * (K)^2) + (2 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r1c2 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r1c2,ds,List.map_cons,List.map_nil]
      rw [hd0,hd1]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (3 * K)),(-1 + (-16 * (K)^2) + (2 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-7/4:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (3 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : ((-1/2:ℝ) + ((-1/2:ℝ) * (q:ℝ)) + (-1 * (-1 + (q:ℝ)) * (-2 + (q:ℝ))))=(((-1 + (-16 * (K)^2) + (2 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r1c3 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r1c3,ds,List.map_cons,List.map_nil]
      rw [hd0,hd1]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (3 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-7/4:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (3 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r1c4 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r1c4,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have he : r1c5 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r1c5,ds,List.map_cons,List.map_nil]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi

theorem residue2_interior {q K:ℤ} {x:ℝ} {m n:ℕ}
    (hK:2≤K) (horder:q=4*K+2) (hxl:(q:ℝ)-1/2≤x) (hm:4≤m)
    (hn:2≤n) (hnm:n≤m) (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0)
    {c:Cell} (hc:c∈chain2 q n) (hi:Inside q c (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hq:8≤q := by omega
  simp only [chain2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have hk : ((-3/2:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c0 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r2c0,ds,List.map_cons,List.map_nil]
      rw [hk]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((5 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((3/2:ℝ) + ((-7/4:ℝ) * (q:ℝ)) + ((q:ℝ) * (-1 + (q:ℝ))))=((((5 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-3/2:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c1 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r2c1,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (-5 * K)),(-1 + (-16 * (K)^2) + (-7 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-3/2:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (-5 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : ((1/2:ℝ) + ((-3/4:ℝ) * (q:ℝ)) + (-1 * (-1 + (q:ℝ)) * (-2 + (q:ℝ))))=(((-1 + (-16 * (K)^2) + (-7 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c2 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r2c2,ds,List.map_cons,List.map_nil]
      rw [hd0,hd1]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (-5 * K)),(-2 + (-16 * (K)^2) + (-7 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-3/2:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (-5 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : ((-1/2:ℝ) + ((-3/4:ℝ) * (q:ℝ)) + (-1 * (-1 + (q:ℝ)) * (-2 + (q:ℝ))))=(((-2 + (-16 * (K)^2) + (-7 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c3 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r2c3,ds,List.map_cons,List.map_nil]
      rw [hd0,hd1]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [((-16 * (K)^2) + (-5 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-3/2:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=((((-16 * (K)^2) + (-5 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c4 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r2c4,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(-1 + (-16 * (K)^2) + (-5 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-5/2:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-1 + (-16 * (K)^2) + (-5 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r2c5 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r2c5,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have he : r2c6 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r2c6,ds,List.map_cons,List.map_nil]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi

theorem residue3_interior {q K:ℤ} {x:ℝ} {m n:ℕ}
    (hK:2≤K) (horder:q=4*K+3) (hxl:(q:ℝ)-1/2≤x) (hm:4≤m)
    (hn:2≤n) (hnm:n≤m) (hTl:-(1:ℝ)/2≤T q x m) (hTr:T q x m≤0)
    {c:Cell} (hc:c∈chain3 q n) (hi:Inside q c (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hq:8≤q := by omega
  simp only [chain3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have hk : ((-7/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c0 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c0,ds,List.map_cons,List.map_nil]
      rw [hk]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(2 + (12 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-1 + (q:ℝ)) * (-2 + (q:ℝ)))=(((2 + (12 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-7/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c1 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c1,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(1 + (12 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (-1 + ((-1 + (q:ℝ)) * (-2 + (q:ℝ))))=(((1 + (12 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-7/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=(((-1 + K):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c2 q n=Phi q (((-1 + K):ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c2,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤(-1 + K))
      (by omega : 4*((-1 + K))≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have hk : ((-3/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=((K:ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c3 q n=Phi q ((K:ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c3,ds,List.map_cons,List.map_nil]
      rw [hk]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤K)
      (by omega : 4*(K)≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(5 + (16 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (2 + ((q:ℝ) * (-2 + (q:ℝ))))=(((5 + (16 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-3/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=((K:ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c4 q n=Phi q ((K:ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c4,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤K)
      (by omega : 4*(K)≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(4 + (16 * K) + (16 * (K)^2))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : (1 + ((q:ℝ) * (-2 + (q:ℝ))))=(((4 + (16 * K) + (16 * (K)^2)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hk : ((-3/4:ℝ) + ((1/4:ℝ) * (q:ℝ)))=((K:ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c5 q n=Phi q ((K:ℤ):ℝ) (ds.map (fun d:ℤ => (d:ℝ))) (etaPhi q n) := by
      simp only [r3c5,ds,List.map_cons,List.map_nil]
      rw [hk,hd0]
    rw [he] at hi
    exact PronicCentralCapture.Phi_cell_interior hq (by omega : 0≤K)
      (by omega : 4*(K)≤q) hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(-3 + (-16 * (K)^2) + (-13 * K)),(-2 + (-16 * (K)^2) + (-12 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      all_goals apply abs_le.mpr; constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-9/4:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-3 + (-16 * (K)^2) + (-13 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have hd1 : (-1 * (-1 + (q:ℝ)) * (-2 + (q:ℝ)))=(((-2 + (-16 * (K)^2) + (-12 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c6 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r3c6,ds,List.map_cons,List.map_nil]
      rw [hd0,hd1]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := [(-3 + (-16 * (K)^2) + (-13 * K))]
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
      subst d
      apply abs_le.mpr
      constructor <;> dsimp [h] <;> rw [horder] <;> nlinarith only [hK,sq_nonneg (K-2)]
    have hd0 : ((-9/4:ℝ) + (-1 * ((q:ℝ))^2) + ((11/4:ℝ) * (q:ℝ)))=(((-3 + (-16 * (K)^2) + (-13 * K)):ℤ):ℝ) := by
      rw [horder]
      push_cast
      ring
    have he : r3c7 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r3c7,ds,List.map_cons,List.map_nil]
      rw [hd0]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi
  · let ds : List ℤ := []
    have hadm : ∀d∈ds,|d|≤h q := by
      intro d hd
      simp [ds] at hd
    have he : r3c8 q n=PronicCentralCells.P q (ds.map (fun d:ℤ => (d:ℝ))) (etaP q n) := by
      simp only [r3c8,ds,List.map_cons,List.map_nil]
    rw [he] at hi
    exact PronicCentralCapture.P_cell_interior hq hxl hm hn hnm hTl hTr ds (by norm_num [ds]) hadm hi

end ArithmeticTopology.CentralChainCapture
#print axioms ArithmeticTopology.CentralChainCapture.residue0_interior
#print axioms ArithmeticTopology.CentralChainCapture.residue1_interior
#print axioms ArithmeticTopology.CentralChainCapture.residue2_interior
#print axioms ArithmeticTopology.CentralChainCapture.residue3_interior
