import ArithmeticTopology.RightShapeArcs
import ArithmeticTopology.ProperCurveDepth
import ArithmeticTopology.ProperCurveCover

noncomputable section
open Set
namespace ArithmeticTopology.ProperShapeGeometry
open BentGraphSeparatorGeometry ProperCurveCover ProperCurveDepth BarrierFamilies

theorem of_five_arcs {p h : ℤ} (hp : 5≤p)
    (hl : p^2-2*p+2≤h) (hu : h≤p^2-p-1) {a b k g : ℝ}
    (ha : 1≤a) (hb : 0≤b) (hk0 : 0≤k) (hk1 : k≤1)
    (ho : a+b<1+k) (hg : 0<g) (hcut : join p<1-g/(p:ℝ))
    (hA : WithDepth h (fun t=>lower p a b (t/(p:ℝ)^2)) (fun t=>t/(p:ℝ)^2))
    (hB : WithDepth h (fun t=>(1-t)*lower p a b (join p)+t*upper p k (join p)) (fun _=>join p))
    (hC : WithDepth h (fun t=>upper p k (join p+(1-g/(p:ℝ)-join p)*t))
      (fun t=>join p+(1-g/(p:ℝ)-join p)*t))
    (hD : WithDepth h (fun t=>upper p k (1-g*t/(p:ℝ))) (fun t=>1-g*t/(p:ℝ)))
    (hE : WithDepth h (fun t=>upper p k (1+((p:ℝ)/2-1)*t)) (fun t=>1+((p:ℝ)/2-1)*t)) :
    RightShapeArcs.HasRightArcsWith h 5 (CertifiedDepth h.toNat 6) := by
  have hpr : (5:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hpn : (p:ℝ)≠0 := ne_of_gt hp0
  have hp2 : (0:ℝ)<(p:ℝ)^2 := by positivity
  have hh : 1≤h := by nlinarith [sq_nonneg (p-1)]
  let H : ℕ := h.toNat
  have hH : (H:ℤ)=h := Int.toNat_of_nonneg (by omega)
  have hH1 : 1≤H := by omega
  have hhr : (H:ℝ)≤(p:ℝ)^2-p-1 := by exact_mod_cast (show (H:ℤ)≤p^2-p-1 by omega)
  obtain ⟨x,hxc,hxx⟩ := ProperSeparatorWitness.exists_right_witness hp hl hk1
  have hTpos : 0<join (p:ℝ) := by unfold join;positivity
  refine RightShapeArcs.of_bent
    (a:=(p:ℝ)-1/(2*p)+b/(p:ℝ)^3) (b:=a/(p:ℝ))
    (c:=(p:ℝ)-1/(2*p)+k/(p:ℝ)^3) (d:=1/(p:ℝ))
    (fun t=>by unfold lower;ring) (fun t=>by unfold upper;ring) hTpos.le
    (fun t ht=>(graphs_order hp0 ha ho ht.2).le) ?_ ?_ ?_
    (ne_of_gt (by have H:=lower_gt_one hpr (show 0≤a by linarith) hb (T:=0) le_rfl;linarith))
    hTpos hxc (Or.inr hxx) ?_
  · intro z hz hx
    let t := z.im^2*(p:ℝ)^2
    have ht0 : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := (le_div_iff₀ hp2).mp hz
    have he : t/(p:ℝ)^2=z.im^2 := by dsimp [t]; field_simp
    exact hA t ⟨ht0,ht1⟩ z (by simpa only [he] using hx) he.symm
  · intro z hz hlz huz
    have hd : 0<upper p k (join p)-lower p a b (join p) :=
      sub_pos.mpr (graphs_order hp0 ha ho le_rfl)
    have hd0 : upper p k (join p)-lower p a b (join p)≠0 := ne_of_gt hd
    let t := (z.re-lower p a b (join p))/(upper p k (join p)-lower p a b (join p))
    have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
    apply hB t ht z _ hz
    dsimp [t]
    field_simp [hd0]
    ring
  · intro z hz hx
    rw [← hH] at hC hD hE ⊢
    exact upper_with_depth hH1 hpr hk0 hg hcut hhr hC hD hE hz hx
  · intro z hz
    rcases hz with hL | hU
    · exact (lower_gt_one hpr (show 0≤a by linarith) hb (sq_nonneg z.im)).trans hL.2
    · exact (upper_gt_one hpr hk0 (sq_nonneg z.im)).trans hU

end ArithmeticTopology.ProperShapeGeometry
#print axioms ArithmeticTopology.ProperShapeGeometry.of_five_arcs
