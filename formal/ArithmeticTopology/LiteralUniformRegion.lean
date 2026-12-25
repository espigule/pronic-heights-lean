import ArithmeticTopology.UniformBoundedSeparators

noncomputable section
open Set
namespace ArithmeticTopology.LiteralUniformRegion
open GraphSeparatorGeometry UniformBoundedGeometry BoundedUniformModel BoundedResidueGuards BoundedUniformPrefix

def omega (q:ℤ) : Set ℂ := region (leftGraph q (residue q)) (rightGraph q) (capHeight q (residue q))

def chart (q v Y:ℝ) : ℂ := ⟨X q v (Y^2),Y/Real.sqrt q⟩
def chartDomain (q:ℤ) : Set (ℝ×ℝ) :=
  {p|p.2^2<residue q+1/8 ∧ p.2^2-residue q+1/16<p.1 ∧ p.1<17/16}

theorem chart_mem_iff {q:ℤ} (hq:22≤q) (v Y:ℝ) :
    chart q v Y∈omega q ↔ (v,Y)∈chartDomain q := by
  have hqr:(22:ℝ)≤q:=by exact_mod_cast hq
  have hq0:(0:ℝ)<q:=by linarith
  have hqn:(q:ℝ)≠0:=ne_of_gt hq0
  have hs:Real.sqrt (q:ℝ)^2=q:=Real.sq_sqrt hq0.le
  have hi:(Y/Real.sqrt (q:ℝ))^2=Y^2/q:=by rw [div_pow,hs]
  have he:(q:ℝ)*(Y^2/q)=Y^2:=by field_simp
  have hmono:=X_strictMono (show (2:ℝ)<q by linarith) (Y^2)
  change (Y/Real.sqrt (q:ℝ))^2<capHeight q (residue q) ∧
      leftGraph q (residue q) ((Y/Real.sqrt (q:ℝ))^2)<X q v (Y^2) ∧
      X q v (Y^2)<rightGraph q ((Y/Real.sqrt (q:ℝ))^2) ↔ _
  rw [hi]
  simp only [leftGraph,rightGraph,capHeight,he,div_lt_div_iff_of_pos_right hq0,
    hmono.lt_iff_lt,chartDomain,mem_setOf_eq,Prod.fst,Prod.snd]

theorem omega_eq_chart_image {q:ℤ} (hq:22≤q) :
    omega q=(fun p:ℝ×ℝ=>chart q p.1 p.2) '' chartDomain q := by
  ext z
  constructor
  · intro hz
    have hqr:(22:ℝ)≤q:=by exact_mod_cast hq
    have hq0:(0:ℝ)<q:=by linarith
    have hqn:(q:ℝ)≠0:=ne_of_gt hq0
    have hqn2:(q:ℝ)-2≠0:=by linarith
    have hsn:Real.sqrt (q:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 hq0)
    let Y:=z.im*Real.sqrt (q:ℝ)
    let v:=(z.re-X q 0 (Y^2))*(2*(q:ℝ)^3)/((q:ℝ)-2)
    have he:chart q v Y=z:=by
      apply Complex.ext
      · change X q v (Y^2)=z.re
        dsimp [v,X]
        field_simp
        ring
      · change Y/Real.sqrt (q:ℝ)=z.im
        dsimp [Y]
        field_simp
    exact ⟨(v,Y),(chart_mem_iff hq v Y).1 (he ▸ hz),he⟩
  · rintro ⟨⟨v,Y⟩,hD,rfl⟩
    exact (chart_mem_iff hq v Y).2 hD

theorem region_facts {h:ℤ} {q C:ℝ} (hq:22≤q) (hC0:1/8≤C) (_hC1:C≤7/8)
    (hleft : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (w-C+1/16) w → z.im^2=w/q → z∉coreClosure h)
    (htop : ∀ v ∈ Icc (3/16:ℝ) (17/16), ∀ z : ℂ,
      z.re=X q v (C+1/8) → z.im^2=(C+1/8)/q → z∉coreClosure h)
    (hright : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (17/16) w → z.im^2=w/q → z∉coreClosure h)
    {v:ℝ} (hv0:-C+1/16<v) (hv1:v<17/16) :
    Disjoint (frontier (region (leftGraph q C) (rightGraph q) (capHeight q C))) (coreClosure h) ∧
      (X q v 0:ℂ)∈region (leftGraph q C) (rightGraph q) (capHeight q C) := by
  have hq0 : 0<q := by linarith
  have hqn : q≠0 := ne_of_gt hq0
  have hq2 : 2<q := by linarith
  have hC : 0<C+1/8 := by linarith
  have hcont := graphs_continuous q C
  have hheight : 0<capHeight q C := div_pos hC hq0
  have heq : q*capHeight q C=C+1/8 := by unfold capHeight; field_simp; ring
  have hwidth : leftGraph q C (capHeight q C)<rightGraph q (capHeight q C) := by
    unfold leftGraph rightGraph
    rw [heq]
    exact X_strictMono hq2 _ (by norm_num)
  have hex : Disjoint (frontier (region (leftGraph q C) (rightGraph q) (capHeight q C))) (coreClosure h) := by
    apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨t,ht,hl|hu|hr⟩:=frontier_three_graphs hcont.1 hcont.2 hheight hwidth hz
    · have hw : (C+1/8)*t∈Icc (0:ℝ) (C+1/8) :=
        ⟨mul_nonneg hC.le ht.1,by nlinarith [ht.2]⟩
      have hqt:q*(t*capHeight q C)=(C+1/8)*t:=by rw [mul_left_comm,heq];ring
      apply hleft _ hw z
      · simpa [leftGraph,hqt] using hl.1
      · rw [hl.2];unfold capHeight;ring
    · apply htop (3/16+(14/16)*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
      · rw [top_interpolation hqn] at hu
        exact hu.1
      · exact hu.2
    · have hw : (C+1/8)*t∈Icc (0:ℝ) (C+1/8) :=
        ⟨mul_nonneg hC.le ht.1,by nlinarith [ht.2]⟩
      have hqt:q*(t*capHeight q C)=(C+1/8)*t:=by rw [mul_left_comm,heq];ring
      apply hright _ hw z
      · simpa [rightGraph,hqt] using hr.1
      · rw [hr.2];unfold capHeight;ring
  refine ⟨hex,?_⟩
  · change (0:ℝ)^2<capHeight q C ∧ leftGraph q C ((0:ℝ)^2)<X q v 0 ∧
      X q v 0<rightGraph q ((0:ℝ)^2)
    simpa [leftGraph,rightGraph] using
      And.intro hheight (And.intro (X_strictMono hq2 0 hv0) (X_strictMono hq2 0 hv1))

/-- Both literal geometric conclusions for the displayed uniform square-adjacent domain. -/
theorem lower_residual_region {q:ℕ} (hq:22≤q) :
    Disjoint (frontier (omega (q:ℤ))) (coreClosure ((q:ℤ)^2)) ∧
      (omega (q:ℤ) ∩ interior (coreClosure ((q:ℤ)^2-2))).Nonempty := by
  have hqz:(22:ℤ)≤q:=by exact_mod_cast hq
  have hqr:(22:ℝ)≤q:=by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩:=residue_bounds (q:ℤ)
  have hw:∃v:ℝ,(X q v 0:ℂ)∈interior (coreClosure ((q:ℤ)^2-2)) ∧
      -residue q+1/16<v ∧ v<17/16:=by
    by_cases h40:40≤q
    · obtain ⟨v,hv,ha,hb⟩:=UniformBoundedWitnessFamily.large_witness h40
      exact ⟨v,interior_mono (coreClosure_mono (by omega)) hv,ha,hb⟩
    · exact FiniteUniformWitnessGeometry.finite_witness hqz
        (by exact_mod_cast (show q≤39 by omega)) (residue_floor (q:ℤ))
  obtain ⟨v,hv,ha,hb⟩:=hw
  obtain ⟨hf,hin⟩:=region_facts hqr hC0 hC1
    (fun _ hw _ hx hT=>UniformBoundedSeparators.left_excluded hq hw.1 hw.2 hx hT)
    (fun _ hw _ hx hT=>UniformBoundedSeparators.top_excluded hq hw.1 hw.2 hx hT)
    (fun _ hw _ hx hT=>UniformBoundedSeparators.right_excluded hq hw.1 hw.2 hx hT) ha hb
  exact ⟨hf,(X q v 0:ℂ),hin,hv⟩

end ArithmeticTopology.LiteralUniformRegion
#print axioms ArithmeticTopology.LiteralUniformRegion.lower_residual_region

#print axioms ArithmeticTopology.LiteralUniformRegion.omega_eq_chart_image
