import ArithmeticTopology.ParameterPersistence
import ArithmeticTopology.CorePrefixExclusion
import ArithmeticTopology.UniformVerticalSeparator

noncomputable section
namespace ArithmeticTopology.LiteralSeparatorPrinciples
open Set SupportCoordinateBounds UniformVerticalSeparator

/-- Literal open-neighbourhood exclusion, including real contacts. -/
theorem finite_exclusion_neighborhood {h:ℕ} (hh:1≤h) {c:ℂ} (hc:1<c.re) {N:ℕ}
    (he:CorePrefixExclusion.Escapes h c N (2*c.re,1)) :
    ∃U:Set ℂ,IsOpen U ∧ c∈U ∧ Disjoint U (coreClosure (h:ℤ)) := by
  refine ⟨CorePrefixExclusion.region h N,CorePrefixExclusion.region_isOpen _ _,⟨hc,he⟩,?_⟩
  exact Set.disjoint_left.mpr (fun z hz=>CorePrefixExclusion.escapes_not_mem_core hh hz.1 hz.2)

/-- The rational cut formula applies to arbitrary real a with integer 2a−1. -/
theorem rational_cut_excluded {h:ℕ} (hh:1≤h) {a:ℝ} (ha:3≤a) {k:ℤ}
    (hk:(k:ℝ)=2*a-1) (hQ:(h:ℝ)≤a^2-3) {c:ℂ} (hc:c.re=cut a) :
    c∉coreClosure (h:ℤ) := by
  obtain ⟨hA,hB⟩:=cut_margins ha hQ
  apply CorePrefixExclusion.escapes_not_mem_core hh (hc ▸ cut_gt_one ha)
  apply vertical_escape_of_margins (k:=k) (cut_gt_one ha) _ _ hc
  · simpa [hk] using hA
  · convert hB using 1
    rw [hk]
    ring

def normalize (c:ℂ) (s:ℝ×ℝ) : ℝ×ℝ := (s.2,s.1/‖c‖)

theorem normalize_step {c:ℂ} (hc:c≠0) (d:ℤ) (s:ℝ×ℝ) :
    normalize c (SupportCoordinateBounds.step c d s)=
      StripInvariance.step ‖c‖ c.re d (normalize c s) := by
  have hn:‖c‖≠0:=norm_ne_zero_iff.mpr hc
  have hs:‖c‖^2=c.re^2+c.im^2:=by rw [Complex.sq_norm];simp [Complex.normSq_apply,pow_two]
  apply Prod.ext
  · dsimp [normalize,SupportCoordinateBounds.step,StripInvariance.step]
    field_simp
  · dsimp [normalize,SupportCoordinateBounds.step,StripInvariance.step]
    field_simp
    rw [←hs]
    ring

theorem normalize_run {c:ℂ} (hc:c≠0) {D:Type*} (digit:D→ℤ) (ds:List D) (s:ℝ×ℝ) :
    normalize c (InvariantOrbits.run (fun d=>SupportCoordinateBounds.step c (digit d)) ds s)=
      InvariantOrbits.run (fun d=>StripInvariance.step ‖c‖ c.re (digit d)) ds (normalize c s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [InvariantOrbits.run,ih,normalize_step hc]

/-- The original polynomial (S,V) coordinates enter the strict inner trap.
No nonreal assumption is needed, so this also covers continued real contacts. -/
theorem strict_inner_entry {h:ℕ} (hh:1≤h) {c:ℂ} (hc:1<c.re)
    (hroom:c.re^2+c.im^2+2*c.re<2*(h:ℝ)+1)
    (ds:List {d:ℤ // |d|≤(h:ℤ)})
    (hV:|(InvariantOrbits.run (fun d:{d:ℤ // |d|≤(h:ℤ)}=>SupportCoordinateBounds.step c d.val) ds (2*c.re,1)).2|<
      (2*(h:ℝ)+1-2*c.re)/(2*(c.re^2+c.im^2)))
    (hS:|(InvariantOrbits.run (fun d:{d:ℤ // |d|≤(h:ℤ)}=>SupportCoordinateBounds.step c d.val) ds (2*c.re,1)).1|<
      (2*(h:ℝ)+1)/2) : c∈interior (coreClosure (h:ℤ)) := by
  have hnorm:1<‖c‖:=hc.trans_le (Complex.re_le_norm c)
  have hc0:c≠0:=norm_pos_iff.mp (by linarith)
  have hn:0<‖c‖:=by linarith
  have hs:‖c‖^2=c.re^2+c.im^2:=by rw [Complex.sq_norm];simp [Complex.normSq_apply,pow_two]
  apply ParameterPersistence.strict_strip_entry_interior_core hnorm (by linarith) h hh (by rwa [hs]) ds
  have hr:=normalize_run hc0 (fun d:{d:ℤ // |d|≤(h:ℤ)}=>d.val) ds (2*c.re,1)
  dsimp only [normalize] at hr
  rw [←hr]
  constructor
  · simpa [normalize,StripInvariance.tau,hs] using hV
  · change |_/‖c‖|<(2*(h:ℝ)+1)/(2*‖c‖)
    rw [abs_div,abs_of_pos hn]
    have H:((2*(h:ℝ)+1)/2)/‖c‖=(2*(h:ℝ)+1)/(2*‖c‖):=by ring
    rw [←H]
    exact (div_lt_div_iff_of_pos_right hn).mpr hS

end ArithmeticTopology.LiteralSeparatorPrinciples
#print axioms ArithmeticTopology.LiteralSeparatorPrinciples.strict_inner_entry
#print axioms ArithmeticTopology.LiteralSeparatorPrinciples.rational_cut_excluded
#print axioms ArithmeticTopology.LiteralSeparatorPrinciples.finite_exclusion_neighborhood
