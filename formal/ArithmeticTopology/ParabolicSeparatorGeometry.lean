import ArithmeticTopology.Classification
import ArithmeticTopology.GeometricInputs
import ArithmeticTopology.ParameterPersistence

/-! Elementary frontier geometry for the bounded separators in the chart
(Re c,(Im c)^2). All three arcs include both signs of the imaginary part. -/
noncomputable section
open Set
namespace ArithmeticTopology.ParabolicSeparatorGeometry

def region (A B R H : ℝ) : Set ℂ :=
  {z | z.im^2 < H ∧ A+B*z.im^2 < z.re ∧ z.re < R}

theorem region_isOpen (A B R H : ℝ) : IsOpen (region A B R H) := by
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  exact (isOpen_lt hi continuous_const).inter
    ((isOpen_lt (continuous_const.add (continuous_const.mul hi)) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

/-- Every frontier point lies on one of the three actual physical arcs;
the real base segment is interior, so it is not added as a spurious edge. -/
theorem frontier_three_arcs {A B R H : ℝ} (hH : 0 < H) (hwidth : A+B*H < R)
    {z : ℂ} (hz : z ∈ frontier (region A B R H)) :
    ∃ t ∈ Icc (0:ℝ) 1,
      (z.re=A+B*(t*H) ∧ z.im^2=t*H) ∨
      (z.re=(1-t)*(A+B*H)+t*R ∧ z.im^2=H) ∨
      (z.re=R ∧ z.im^2=t*H) := by
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  have hclosed : IsClosed {z : ℂ | z.im^2 ≤ H ∧ A+B*z.im^2 ≤ z.re ∧ z.re ≤ R} :=
    (isClosed_le hi continuous_const).inter
      ((isClosed_le (continuous_const.add (continuous_const.mul hi)) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
  have hsub : closure (region A B R H) ⊆
      {z : ℂ | z.im^2 ≤ H ∧ A+B*z.im^2 ≤ z.re ∧ z.re ≤ R} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hclosed
  obtain ⟨hT,hL,hR⟩ := hsub hz.1
  by_cases heT : z.im^2=H
  · let t := (z.re-(A+B*H))/(R-(A+B*H))
    have hd : 0 < R-(A+B*H) := sub_pos.mpr hwidth
    have ht0 : 0 ≤ t := div_nonneg (by rw [heT] at hL; linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ⟨t,⟨ht0,ht1⟩,Or.inr (Or.inl ⟨?_,heT⟩)⟩
    dsimp [t]
    field_simp
    ring
  · have ht : z.im^2 < H := lt_of_le_of_ne hT heT
    have hcases : z.re=A+B*z.im^2 ∨ z.re=R := by
      by_contra hn
      push_neg at hn
      have hu : z ∈ region A B R H :=
        ⟨ht,lt_of_le_of_ne hL (Ne.symm hn.1),lt_of_le_of_ne hR hn.2⟩
      exact hz.2 (by rwa [(region_isOpen A B R H).interior_eq])
    let t := z.im^2/H
    have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hH.le
    have ht1 : t ≤ 1 := (div_le_one hH).mpr hT
    have he : z.im^2=t*H := by dsimp [t]; field_simp
    refine ⟨t,⟨ht0,ht1⟩,?_⟩
    rcases hcases with hleft|hright
    · exact Or.inl ⟨by rw [← he,hleft],he⟩
    · exact Or.inr (Or.inr ⟨hright,he⟩)

/-- Actual exclusions on the three arcs and actual witnesses on the two sides
produce the existing core-separator predicate. No curve theorem is assumed. -/
theorem separator_of_three_arcs {h : ℤ} {A B R H : ℝ}
    (hH : 0 < H) (hwidth : A+B*H < R)
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=A+B*(t*H) → z.im^2=t*H → z ∉ coreClosure h)
    (htop : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=(1-t)*(A+B*H)+t*R → z.im^2=H → z ∉ coreClosure h)
    (hright : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=R → z.im^2=t*H → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region A B R H)
    (hy : y ∈ coreClosure h) (hyU : y ∉ region A B R H) :
    Classification.HasCoreSeparator h := by
  refine ⟨region A B R H,region_isOpen A B R H,?_,x,y,hx,hxU,hy,hyU⟩
  apply Set.disjoint_left.mpr
  intro z hz
  obtain ⟨t,ht,hcases⟩ := frontier_three_arcs hH hwidth hz
  rcases hcases with hl|htp|hr
  · exact hleft t ht z hl.1 hl.2
  · exact htop t ht z htp.1 htp.2
  · exact hright t ht z hr.1 hr.2

/-- The B01 real witness is in the actual core interior through the genuine
three-digit word 10,-20,-23 and the proved trace-entry persistence theorem. -/
theorem b01_witness_mem_interior : (549/100 : ℂ) ∈ interior (coreClosure 23) := by
  let ds : List {d : ℤ // |d| ≤ (23 : ℤ)} :=
    [⟨10,by norm_num⟩,⟨-20,by norm_num⟩,⟨-23,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 549/100) (by norm_num) 23 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- Exact physical geometry of bounded separator B01 (order24, height23).
Only the three arc exclusions remain explicit inputs; its actual core witnesses,
open region and frontier coverage are proved. -/
theorem b01_separator_of_arcs
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=1364663/250000+(13/200)*(t*(7/10)) → z.im^2=t*(7/10) → z ∉ coreClosure 23)
    (htop : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=(1-t)*(688019/125000)+t*(119/20) → z.im^2=7/10 → z ∉ coreClosure 23)
    (hright : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=119/20 → z.im^2=t*(7/10) → z ∉ coreClosure 23)
    : Classification.HasCoreSeparator 23 := by
  refine separator_of_three_arcs (A := 1364663/250000) (B := 13/200)
    (R := 119/20) (H := 7/10) (by norm_num) (by norm_num)
    hleft ?_ hright (interior_subset b01_witness_mem_interior) ?_ (y := 1) ?_ ?_
  · intro t ht z hz hzT
    apply htop t ht z _ hzT
    norm_num at hz ⊢
    exact hz
  · norm_num [region]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)
  · norm_num [region]

end ArithmeticTopology.ParabolicSeparatorGeometry
#print axioms ArithmeticTopology.ParabolicSeparatorGeometry.region_isOpen
#print axioms ArithmeticTopology.ParabolicSeparatorGeometry.frontier_three_arcs
#print axioms ArithmeticTopology.ParabolicSeparatorGeometry.separator_of_three_arcs

#print axioms ArithmeticTopology.ParabolicSeparatorGeometry.b01_separator_of_arcs

#print axioms ArithmeticTopology.ParabolicSeparatorGeometry.b01_witness_mem_interior
