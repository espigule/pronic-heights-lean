import ArithmeticTopology.ProperCurveCover
import ArithmeticTopology.BarrierFamilies
noncomputable section
open Set
namespace ArithmeticTopology.ProperCurveDepth
open ProperCurveCover BarrierFamilies

def WithDepth (h:ℤ) (f g:ℝ→ℝ) : Prop :=
  ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=f t→z.im^2=g t→z∉coreClosure h ∧ CertifiedDepth h.toNat 6 z

/-- Every nonnegative upper offset has an actual radial exclusion beyond T=p/2. -/
theorem tail_with_depth {h : ℕ} (hh : 1≤h) {p k : ℝ} (hp : 5≤p) (hk : 0≤k)
    (hheight : (h:ℝ)≤p^2-p-1) {z:ℂ} (hT : p/2≤z.im^2)
    (hx : z.re=upper p k (z.im^2)) : z∉coreClosure (h:ℤ) ∧ CertifiedDepth h 6 z := by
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
  exact ⟨CoreRadialBound.not_mem_core_of_radial_bound hh (by linarith),certified_of_radial (by linarith)⟩

/-- The normalized C,D,E arcs and radial end cover the entire long graph. -/
theorem upper_with_depth {h : ℕ} (hh : 1≤h) {p k g : ℝ}
    (hp : 5≤p) (hk : 0≤k) (hg : 0<g) (hcut : join p<1-g/p)
    (hheight : (h:ℝ)≤p^2-p-1)
    (hC : WithDepth (h:ℤ) (fun t=>upper p k (join p+(1-g/p-join p)*t))
      (fun t=>join p+(1-g/p-join p)*t))
    (hD : WithDepth (h:ℤ) (fun t=>upper p k (1-g*t/p)) (fun t=>1-g*t/p))
    (hE : WithDepth (h:ℤ) (fun t=>upper p k (1+(p/2-1)*t)) (fun t=>1+(p/2-1)*t))
    {z:ℂ} (hz : join p≤z.im^2) (hx : z.re=upper p k (z.im^2)) :
    z∉coreClosure (h:ℤ) ∧ CertifiedDepth h 6 z := by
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
  exact tail_with_depth hh hp hk hheight (by linarith) hx


end ArithmeticTopology.ProperCurveDepth
