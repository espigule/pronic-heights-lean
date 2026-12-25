import ArithmeticTopology.ProperUniformGeometry
import ArithmeticTopology.ProperSeparatorWitness

/-! Shared five-arc and radial-tail assembly for uniform and fixed proper separators. -/
noncomputable section
open Set
namespace ArithmeticTopology.ProperCurveCover

def lower (p a b T : ℝ) : ℝ := p-1/(2*p)+a*T/p+b/p^3
def upper (p k T : ℝ) : ℝ := p-1/(2*p)+T/p+k/p^3
def join (p : ℝ) : ℝ := 1/p^2

def Misses (h : ℤ) (f g : ℝ→ℝ) : Prop :=
  ∀ t∈Icc (0:ℝ) 1, ∀ z:ℂ, z.re=f t → z.im^2=g t → z∉coreClosure h

theorem lower_gt_one {p a b T : ℝ} (hp : 5≤p) (ha : 0≤a) (hb : 0≤b) (hT : 0≤T) :
    1<lower p a b T := by
  have hp0 : 0<p := by linarith
  have hd : 1/(2*p)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht : 0≤a*T/p := by positivity
  have hb' : 0≤b/p^3 := by positivity
  unfold lower
  linarith

theorem upper_gt_one {p k T : ℝ} (hp : 5≤p) (hk : 0≤k) (hT : 0≤T) :
    1<upper p k T := by
  simpa [upper,lower] using lower_gt_one hp (a:=1) (by norm_num) hk hT

theorem graphs_order {p a b k T : ℝ} (hp : 0<p) (ha : 1≤a)
    (ho : a+b<1+k) (hT : T≤join p) : lower p a b T<upper p k T := by
  have hpn : p≠0 := ne_of_gt hp
  have hps : 0<p^2 := by positivity
  have ht : T*p^2≤1 := (le_div_iff₀ hps).mp hT
  have hm : 0≤(a-1)*(1-T*p^2) := mul_nonneg (by linarith) (by linarith)
  have he : (upper p k T-lower p a b T)*p^3=(a-1)*(1-T*p^2)+(1+k-a-b) := by
    unfold upper lower
    field_simp
    ring
  have hd : 0<p^3 := by positivity
  nlinarith

/-- Every nonnegative upper offset has an actual radial exclusion beyond T=p/2. -/
theorem tail_not_mem_core {h : ℕ} (hh : 1≤h) {p k : ℝ} (hp : 5≤p) (hk : 0≤k)
    (hheight : (h:ℝ)≤p^2-p-1) {z:ℂ} (hT : p/2≤z.im^2)
    (hx : z.re=upper p k (z.im^2)) : z∉coreClosure (h:ℤ) := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have hxp : p+(z.im^2-1/2)/p≤z.re := by
    rw [hx]
    unfold upper
    have hh : 0≤k/p^3 := by positivity
    have he : p-1/(2*p)+z.im^2/p=p+(z.im^2-1/2)/p := by field_simp; ring
    linarith
  have hbase : 0≤p+(z.im^2-1/2)/p := by
    have hz : 0≤(z.im^2-1/2)/p := div_nonneg (by linarith) hp0.le
    linarith
  have hsquare : (p+(z.im^2-1/2)/p)^2≤z.re^2 := sq_le_sq₀ hbase (hbase.trans hxp) |>.mpr hxp
  have hid : (p+(z.im^2-1/2)/p)^2=p^2+2*z.im^2-1+((z.im^2-1/2)/p)^2 := by
    field_simp
    ring
  have hnorm : ‖z‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm]; simp [Complex.normSq_apply,pow_two]
  have hb : (p+1/2)^2<‖z‖^2 := by nlinarith [sq_nonneg ((z.im^2-1/2)/p)]
  have hnormgt : p+1/2<‖z‖ := by nlinarith [norm_nonneg z]
  have hsq : (Real.sqrt (h:ℝ))^2=(h:ℝ) := Real.sq_sqrt (Nat.cast_nonneg h)
  have hsqrt : Real.sqrt (h:ℝ)<p-1/2 := by nlinarith [Real.sqrt_nonneg (h:ℝ)]
  exact CoreRadialBound.not_mem_core_of_radial_bound hh (by linarith)

/-- The normalized C,D,E arcs and radial end cover the entire long graph. -/
theorem upper_not_mem_core {h : ℕ} (hh : 1≤h) {p k g : ℝ}
    (hp : 5≤p) (hk : 0≤k) (hg : 0<g) (hcut : join p<1-g/p)
    (hheight : (h:ℝ)≤p^2-p-1)
    (hC : Misses (h:ℤ) (fun t=>upper p k (join p+(1-g/p-join p)*t))
      (fun t=>join p+(1-g/p-join p)*t))
    (hD : Misses (h:ℤ) (fun t=>upper p k (1-g*t/p)) (fun t=>1-g*t/p))
    (hE : Misses (h:ℤ) (fun t=>upper p k (1+(p/2-1)*t)) (fun t=>1+(p/2-1)*t))
    {z:ℂ} (hz : join p≤z.im^2) (hx : z.re=upper p k (z.im^2)) :
    z∉coreClosure (h:ℤ) := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have hgn : g≠0 := ne_of_gt hg
  by_cases hTc : z.im^2≤1-g/p
  · let t := (z.im^2-join p)/(1-g/p-join p)
    have hd : 0<1-g/p-join p := by linarith
    have hd0 : 1-g/p-join p≠0 := ne_of_gt hd
    have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
    have he : join p+(1-g/p-join p)*t=z.im^2 := by
      dsimp [t]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd0]
      ring
    exact hC t ht z (by simpa only [he] using hx) he.symm
  by_cases hTd : z.im^2≤1
  · let t := (1-z.im^2)*p/g
    have ht0 : 0≤t := div_nonneg (mul_nonneg (by linarith) hp0.le) hg.le
    have ht1 : t≤1 := by
      apply (div_le_one hg).mpr
      have ht := (lt_div_iff₀ hp0).mp (show 1-z.im^2<g/p by linarith)
      exact ht.le
    have he : 1-g*t/p=z.im^2 := by dsimp [t]; field_simp [hpn,hgn]
    exact hD t ⟨ht0,ht1⟩ z (by simpa only [he] using hx) he.symm
  by_cases hTe : z.im^2≤p/2
  · let t := (z.im^2-1)/(p/2-1)
    have hd : 0<p/2-1 := by linarith
    have hd0 : p/2-1≠0 := ne_of_gt hd
    have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
    have he : 1+(p/2-1)*t=z.im^2 := by
      dsimp [t]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd0]
      ring
    exact hE t ht z (by simpa only [he] using hx) he.symm
  exact tail_not_mem_core hh hp hk hheight (by linarith) hx

/-- Five actual normalized arc exclusions yield the genuine separator;
radial exclusion and both actual core witnesses are supplied by proved results. -/
theorem separator_of_five_arcs {p h : ℤ} (hp : 5≤p)
    (hl : p^2-2*p+2≤h) (hu : h≤p^2-p-1) {a b k g : ℝ}
    (ha : 1≤a) (hb : 0≤b) (hk0 : 0≤k) (hk1 : k≤1)
    (ho : a+b<1+k) (hg : 0<g) (hcut : join p<1-g/(p:ℝ))
    (hA : Misses h (fun t=>lower p a b (t/(p:ℝ)^2)) (fun t=>t/(p:ℝ)^2))
    (hB : Misses h (fun t=>(1-t)*lower p a b (join p)+t*upper p k (join p)) (fun _=>join p))
    (hC : Misses h (fun t=>upper p k (join p+(1-g/(p:ℝ)-join p)*t))
      (fun t=>join p+(1-g/(p:ℝ)-join p)*t))
    (hD : Misses h (fun t=>upper p k (1-g*t/(p:ℝ))) (fun t=>1-g*t/(p:ℝ)))
    (hE : Misses h (fun t=>upper p k (1+((p:ℝ)/2-1)*t)) (fun t=>1+((p:ℝ)/2-1)*t)) :
    Classification.HasCoreSeparator h := by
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
  refine BentGraphSeparatorGeometry.separator_of_three_parts hcL hcU
    (fun t ht=>(graphs_order hp0 ha ho ht.2).le) ?_ ?_ ?_ hxc (Or.inr hxx)
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure hh (by simp)) ?_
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

end ArithmeticTopology.ProperCurveCover
#print axioms ArithmeticTopology.ProperCurveCover.lower_gt_one
#print axioms ArithmeticTopology.ProperCurveCover.upper_gt_one
#print axioms ArithmeticTopology.ProperCurveCover.graphs_order
#print axioms ArithmeticTopology.ProperCurveCover.tail_not_mem_core
#print axioms ArithmeticTopology.ProperCurveCover.upper_not_mem_core
#print axioms ArithmeticTopology.ProperCurveCover.separator_of_five_arcs
