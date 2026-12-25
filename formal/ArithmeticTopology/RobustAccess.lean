import ArithmeticTopology.CarrierPersistence

/-! Quantitative access-ray separation from a genuine horizontal support gap.
No filled hull, Jordan disk, or connectedness hypothesis is used. -/
noncomputable section
open Set Metric
open scoped Topology
namespace ArithmeticTopology.RobustAccess

private theorem coordinates_near {a b : ℂ} {η : ℝ} (h : dist a b < η) :
    b.re-η<a.re ∧ a.re<b.re+η ∧ b.im-η<a.im ∧ a.im<b.im+η := by
  have hr : |a.re-b.re| < η := (Complex.abs_re_le_norm (a-b)).trans_lt (by simpa [dist_eq_norm] using h)
  have hi : |a.im-b.im| < η := (Complex.abs_im_le_norm (a-b)).trans_lt (by simpa [dist_eq_norm] using h)
  obtain ⟨hr0,hr1⟩ := abs_lt.mp hr
  obtain ⟨hi0,hi1⟩ := abs_lt.mp hi
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def AccessConfiguration (D : Set ℂ) (A₀ A₁ B₀ B₁ v : ℂ) : Prop :=
  A₀.re<(B₀+v).re ∧ (B₀+v).re<A₁.re ∧ A₁.re<(B₁+v).re ∧
  (∀ z ∈ D, (z+v).re=A₀.re → (z+v).im<A₀.im) ∧
  (∀ z ∈ D, (z+v).re=A₁.re → (z+v).im<A₁.im) ∧
  (∀ z ∈ D, z.re=(B₀+v).re → z.im<(B₀+v).im) ∧
  (∀ z ∈ D, z.re=(B₁+v).re → z.im<(B₁+v).im)

/-- A compact set with a horizontal upper-support gap admits robust, strictly
interleaved access rays around one fixed open neighborhood. -/
theorem exists_robust_access {E : Set ℂ} (hE : IsCompact E) {x : ℂ}
    (hx : x∈E) (hx2 : x+2∈E) (hupper : ∀ y∈E, y.im≤x.im)
    {t : ℝ} (ht0 : 0<t) (ht2 : t<2) (hgap : x+(t:ℂ)∉E) :
    ∃ (D : Set ℂ) (b₁ w : ℂ) (η : ℝ),
      IsOpen D ∧ E⊆D ∧ b₁∈E ∧ 0<η ∧
      ∀ A₀ A₁ B₀ B₁ v : ℂ,
        dist A₀ x<η → dist A₁ (x+2)<η → dist B₀ x<η → dist B₁ b₁<η →
        ‖v-w‖<η → AccessConfiguration D A₀ A₁ B₀ B₁ v := by
  classical
  obtain ⟨b₁,hb₁,hmax⟩ := hE.exists_isMaxOn ⟨x,hx⟩ Complex.continuous_re.continuousOn
  have hwide : x.re+2 ≤ b₁.re := by simpa using hmax hx2
  obtain ⟨g,hg,hgsub⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds hgap)
  let r := g/4
  have hr : 0<r := by dsimp [r]; positivity
  let η := min t (min (2-t) r)/100
  have hη : 0<η := div_pos (lt_min ht0 (lt_min (by linarith) hr)) (by norm_num)
  have hηt : 100*η ≤ t := by dsimp [η]; nlinarith [min_le_left t (min (2-t) r)]
  have hη2 : 100*η ≤ 2-t := by
    have hm := (min_le_right t (min (2-t) r)).trans (min_le_left (2-t) r)
    dsimp [η]; nlinarith
  have hηr : 100*η ≤ r := by
    have hm := (min_le_right t (min (2-t) r)).trans (min_le_right (2-t) r)
    dsimp [η]; nlinarith
  let D := thickening η E
  let w : ℂ := (t:ℂ)-(r:ℂ)*Complex.I
  have hwre : w.re=t := by simp [w]
  have hwim : w.im= -r := by simp [w]
  have hbounds (z : ℂ) (hz : z∈D) : z.im<x.im+η ∧ z.re<b₁.re+η := by
    obtain ⟨e,he,hze⟩ := mem_thickening_iff.mp hz
    have hp := coordinates_near hze
    have hem : e.re ≤ b₁.re := hmax he
    exact ⟨by linarith [hupper e he,hp.2.2.2],by linarith [hp.2.1]⟩
  refine ⟨D,b₁,w,η,isOpen_thickening,self_subset_thickening hη E,hb₁,hη,?_⟩
  intro A₀ A₁ B₀ B₁ v hA₀ hA₁ hB₀ hB₁ hv
  have ha₀ := coordinates_near hA₀
  have ha₁ := coordinates_near hA₁
  have hb₀ := coordinates_near hB₀
  have hb₁' := coordinates_near hB₁
  have hv' := coordinates_near (show dist v w<η by simpa [dist_eq_norm] using hv)
  norm_num at ha₁
  rw [hwre,hwim] at hv'
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Complex.add_re]; linarith [ha₀.2.1,hb₀.1,hv'.1]
  · simp only [Complex.add_re]; linarith [hb₀.2.1,hv'.2.1,ha₁.1]
  · simp only [Complex.add_re]; linarith [ha₁.2.1,hb₁'.1,hv'.1]
  · intro z hz _
    simp only [Complex.add_im]
    linarith [(hbounds z hz).1,ha₀.2.2.1,hv'.2.2.2]
  · intro z hz _
    simp only [Complex.add_im]
    linarith [(hbounds z hz).1,ha₁.2.2.1,hv'.2.2.2]
  · intro z hz hzx
    by_contra hzi
    have hzlo : (B₀+v).im ≤ z.im := le_of_not_gt hzi
    have hzup := (hbounds z hz).1
    have hre : |(z-(x+(t:ℂ))).re| < 2*η := by
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      simp only [Complex.add_re] at hzx
      apply abs_lt.mpr
      constructor <;> linarith [hb₀.1,hb₀.2.1,hv'.1,hv'.2.1]
    have him : |(z-(x+(t:ℂ))).im| < r+2*η := by
      simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,add_zero]
      simp only [Complex.add_im] at hzlo
      apply abs_lt.mpr
      constructor <;> linarith [hb₀.2.2.1,hv'.2.2.1]
    have hzp : dist z (x+(t:ℂ)) < r+4*η := by
      rw [dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
    obtain ⟨e,he,hze⟩ := mem_thickening_iff.mp hz
    have hep : dist e (x+(t:ℂ)) < g := by
      have htri := dist_triangle e z (x+(t:ℂ))
      rw [dist_comm e z] at htri
      dsimp [r] at hηr hzp
      linarith
    exact hgsub (show e∈ball (x+(t:ℂ)) g from hep) he
  · intro z hz hzx
    have hb := (hbounds z hz).2
    simp only [Complex.add_re] at hzx
    exfalso
    linarith [hb₁'.1,hv'.1]

end ArithmeticTopology.RobustAccess
#print axioms ArithmeticTopology.RobustAccess.exists_robust_access
