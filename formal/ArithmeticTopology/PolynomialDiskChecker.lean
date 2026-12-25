import ArithmeticTopology.RootSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Exact finite Taylor data certify actual nonreal bounded-height polynomial roots. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialDiskChecker

/-- A rationally evaluable upper bound for the complex norm. -/
def l1 (z : ℂ) : ℝ := |z.re|+|z.im|

/-- The largest component supplies a rationally evaluable lower norm bound. -/
def lin (z : ℂ) : ℝ := max |z.re| |z.im|

def integerPoly (b : ℕ→ℤ) (N : ℕ) : ℤ[X] :=
  ∑k∈range N,monomial k (b k)

theorem integerPoly_coeff (b : ℕ→ℤ) (N k : ℕ) :
    (integerPoly b N).coeff k=if k<N then b k else 0 := by
  simp [integerPoly,finset_sum_coeff,coeff_monomial]

theorem integerPoly_height {h : ℤ} (hh : 0≤h) {b : ℕ→ℤ} {N : ℕ}
    (hb : ∀k<N,|b k|≤h) : HeightBound h (integerPoly b N) := by
  intro k
  rw [integerPoly_coeff]
  split_ifs with hk
  · exact hb k hk
  · simpa using hh

theorem norm_le_l1 (z : ℂ) : ‖z‖≤l1 z := by
  exact Complex.norm_le_abs_re_add_abs_im z

theorem lin_le_norm (z : ℂ) : lin z≤‖z‖ := by
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

/-- A strict finite Taylor inequality forces a zero in the claimed open disk.
The expansion is an exact polynomial identity, not a sampled numerical condition. -/
theorem exists_zero {p : ℤ[X]} {c : ℂ} {r : ℝ} {a0 a1 : ℂ}
    {N : ℕ} {a : ℕ→ℂ} (hr : 0<r)
    (hexp : ∀w:ℂ, p.eval₂ (Int.castRingHom ℂ) (c+w)=
      a0+a1*w+∑k∈range N,a k*w^(k+2))
    (hcheck : 2*l1 a0+∑k∈range N,l1 (a k)*r^(k+2)<r*lin a1) :
    ∃z∈ball c r,p.eval₂ (Int.castRingHom ℂ) z=0 := by
  apply RootSeries.exists_zero_of_center_norm_lt_boundary hr
  · simpa only [Polynomial.eval_map] using
      (p.map (Int.castRingHom ℂ)).differentiable.diffContOnCl
  intro z hz
  have hw : ‖z-c‖=r := by simpa only [mem_sphere,dist_eq_norm] using hz
  have he0 : p.eval₂ (Int.castRingHom ℂ) c=a0 := by simpa using hexp 0
  have he : p.eval₂ (Int.castRingHom ℂ) z=
      a0+a1*(z-c)+∑k∈range N,a k*(z-c)^(k+2) := by
    have hez : c+(z-c)=z := by ring
    simpa only [hez] using hexp (z-c)
  have htail : ‖∑k∈range N,a k*(z-c)^(k+2)‖≤
      ∑k∈range N,l1 (a k)*r^(k+2) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    rw [norm_mul,norm_pow,hw]
    exact mul_le_mul_of_nonneg_right (norm_le_l1 _) (by positivity)
  have hid : a1*(z-c)=(p.eval₂ (Int.castRingHom ℂ) z-a0)-
      ∑k∈range N,a k*(z-c)^(k+2) := by rw [he]; ring
  have hb := norm_sub_le (p.eval₂ (Int.castRingHom ℂ) z-a0)
      (∑k∈range N,a k*(z-c)^(k+2))
  rw [←hid,norm_mul,hw] at hb
  have hb0 := norm_sub_le (p.eval₂ (Int.castRingHom ℂ) z) a0
  have hl := mul_le_mul_of_nonneg_left (lin_le_norm a1) hr.le
  rw [he0]
  have ha := norm_le_l1 a0
  nlinarith

/-- A successful disk certificate for a nonreal disk gives an actual point of
coreClosure, witnessed by a root of the supplied integer polynomial. -/
theorem exists_core_point {h : ℤ} {p : ℤ[X]} (hp : p≠0) (hh : HeightBound h p)
    {c : ℂ} {r : ℝ} {a0 a1 : ℂ} {N : ℕ} {a : ℕ→ℂ}
    (hr : 0<r) (him : r < |c.im|)
    (hexp : ∀w:ℂ, p.eval₂ (Int.castRingHom ℂ) (c+w)=
      a0+a1*w+∑k∈range N,a k*w^(k+2))
    (hcheck : 2*l1 a0+∑k∈range N,l1 (a k)*r^(k+2)<r*lin a1) :
    ∃z∈ball c r,z∈coreClosure h := by
  obtain ⟨z,hz,hzero⟩ := exists_zero hr hexp hcheck
  refine ⟨z,hz,subset_closure ⟨⟨p,hp,hh,hzero⟩,?_⟩⟩
  intro hi
  have hn : ‖z-c‖<r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hc := Complex.abs_im_le_norm (z-c)
  simp only [Complex.sub_im,hi,zero_sub,abs_neg] at hc
  linarith

/-- A simple exact enclosure places the whole certified disk between two graphs. -/
theorem ball_mem_parabolic_strip {c z : ℂ} {r A B H R : ℝ}
    (hz : z∈ball c r) (hB : 0≤B)
    (hcap : (|c.im|+r)^2<H)
    (hleft : A+B*(|c.im|+r)^2<c.re-r) (hright : c.re+r<R) :
    z.im^2<H ∧ A+B*z.im^2<z.re ∧ z.re<R := by
  have hn : ‖z-c‖<r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hi := (Complex.abs_im_le_norm (z-c)).trans_lt hn
  have he := (Complex.abs_re_le_norm (z-c)).trans_lt hn
  simp only [Complex.sub_im,Complex.sub_re] at hi he
  have ha : |z.im| < |c.im|+r := by
    have ht := abs_add (z.im-c.im) c.im
    simpa only [sub_add_cancel] using lt_of_le_of_lt ht (by linarith)
  have hnon : 0≤|c.im|+r := le_of_lt (lt_of_le_of_lt (abs_nonneg _) ha)
  have hs : z.im^2≤(|c.im|+r)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.im) hnon).mpr ha.le
  have hm := mul_le_mul_of_nonneg_left hs hB
  rcases abs_lt.mp he with ⟨hel,her⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem ball_im_sq_lower {c z : ℂ} {r : ℝ}
    (hz : z∈ball c r) (hc : 0≤c.im-r) : (c.im-r)^2<z.im^2 := by
  have hn : ‖z-c‖<r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hi := (Complex.abs_im_le_norm (z-c)).trans_lt hn
  simp only [Complex.sub_im] at hi
  have hl : c.im-r<z.im := by linarith [(abs_lt.mp hi).1]
  exact (sq_lt_sq₀ hc (hc.trans hl.le)).mpr hl

end ArithmeticTopology.PolynomialDiskChecker
#print axioms ArithmeticTopology.PolynomialDiskChecker.norm_le_l1
#print axioms ArithmeticTopology.PolynomialDiskChecker.integerPoly_coeff
#print axioms ArithmeticTopology.PolynomialDiskChecker.integerPoly_height
#print axioms ArithmeticTopology.PolynomialDiskChecker.lin_le_norm
#print axioms ArithmeticTopology.PolynomialDiskChecker.exists_zero
#print axioms ArithmeticTopology.PolynomialDiskChecker.exists_core_point
#print axioms ArithmeticTopology.PolynomialDiskChecker.ball_mem_parabolic_strip
#print axioms ArithmeticTopology.PolynomialDiskChecker.ball_im_sq_lower
