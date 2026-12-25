import ArithmeticTopology.RightCoreSeparator
import ArithmeticTopology.ProperCurveCover

/-! The proper-curve construction retains its right exterior separator region. -/
noncomputable section
open Set
namespace ArithmeticTopology.ProperRightGeometry
open BentGraphSeparatorGeometry ProperCurveCover

private theorem right_separator_of_three_parts {h : ℤ} {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) {T : ℝ}
    (horder : ∀ t ∈ Icc (0:ℝ) T, A t ≤ B t)
    (hlower : ∀ z : ℂ, z.im^2 ≤ T → z.re=A (z.im^2) → z ∉ coreClosure h)
    (hconnector : ∀ z : ℂ, z.im^2=T → A T ≤ z.re → z.re ≤ B T → z ∉ coreClosure h)
    (hupper : ∀ z : ℂ, T ≤ z.im^2 → z.re=B (z.im^2) → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region A B T)
    (_hy : y ∈ coreClosure h) (_hyU : y ∉ region A B T)
    (hr : region A B T ⊆ {z : ℂ | 1 < z.re}) :
    RightCoreSeparator.HasRightSeparator h := by
  refine ⟨region A B T,region_isOpen hA hB T,?_,hr,x,hx,hxU⟩
  apply Set.disjoint_left.mpr
  intro z hz
  rcases frontier_three_parts hA hB horder hz with ha|hb|hc
  · exact hlower z ha.1 ha.2
  · exact hconnector z hb.1 hb.2.1 hb.2.2
  · exact hupper z hc.1 hc.2

theorem right_separator_of_five_arcs {p h : ℤ} (hp : 5≤p)
    (hl : p^2-2*p+2≤h) (hu : h≤p^2-p-1) {a b k g : ℝ}
    (ha : 1≤a) (hb : 0≤b) (hk0 : 0≤k) (hk1 : k≤1)
    (ho : a+b<1+k) (hg : 0<g) (hcut : join p<1-g/(p:ℝ))
    (hA : Misses h (fun t=>lower p a b (t/(p:ℝ)^2)) (fun t=>t/(p:ℝ)^2))
    (hB : Misses h (fun t=>(1-t)*lower p a b (join p)+t*upper p k (join p)) (fun _=>join p))
    (hC : Misses h (fun t=>upper p k (join p+(1-g/(p:ℝ)-join p)*t))
      (fun t=>join p+(1-g/(p:ℝ)-join p)*t))
    (hD : Misses h (fun t=>upper p k (1-g*t/(p:ℝ))) (fun t=>1-g*t/(p:ℝ)))
    (hE : Misses h (fun t=>upper p k (1+((p:ℝ)/2-1)*t)) (fun t=>1+((p:ℝ)/2-1)*t)) :
    RightCoreSeparator.HasRightSeparator h := by
  have hpr : (5:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hpn : (p:ℝ)≠0 := ne_of_gt hp0
  have hp2 : (0:ℝ)<(p:ℝ)^2 := by positivity
  have hh : 1≤h := by nlinarith [sq_nonneg (p-1)]
  let H : ℕ := h.toNat
  have hH : (H:ℤ)=h := Int.toNat_of_nonneg (by omega)
  have hH1 : 1≤H := by omega
  have hhr : (H:ℝ)≤(p:ℝ)^2-p-1 := by exact_mod_cast (show (H:ℤ)≤p^2-p-1 by omega)
  have hcL : Continuous (lower p a b) := by unfold lower; fun_prop
  have hcU : Continuous (upper p k) := by unfold upper; fun_prop
  obtain ⟨x,hxc,hxx⟩ := ProperSeparatorWitness.exists_right_witness hp hl hk1
  refine right_separator_of_three_parts hcL hcU
    (fun t ht=>(graphs_order hp0 ha ho ht.2).le) ?_ ?_ ?_ hxc (Or.inr hxx)
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure hh (by simp)) ?_ ?_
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
    exact upper_not_mem_core hH1 hpr hk0 hg hcut hhr hC hD hE hz hx
  · intro hU
    rcases hU with hL|hU
    · have hs : lower p a b 0<1 := by simpa using hL.2
      linarith [lower_gt_one hpr (show 0≤a by linarith) hb (T:=0) le_rfl]
    · have hs : upper p k 0<1 := by simpa using hU
      linarith [upper_gt_one hpr hk0 (T:=0) le_rfl]
  · intro z hz
    rcases hz with hL | hU
    · exact (lower_gt_one hpr (show 0≤a by linarith) hb (sq_nonneg z.im)).trans hL.2
    · exact (upper_gt_one hpr hk0 (sq_nonneg z.im)).trans hU

end ArithmeticTopology.ProperRightGeometry
#print axioms ArithmeticTopology.ProperRightGeometry.right_separator_of_five_arcs
