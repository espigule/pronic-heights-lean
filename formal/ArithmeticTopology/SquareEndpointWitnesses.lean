import ArithmeticTopology.SquareEndpointSecant

/-! A compact witness set excludes nearby nonreal and multiple zeros at the
square-height endpoint. The alphabet and all infinite series are the actual ones. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.SquareEndpointWitnesses
open MonicRootSeries RealAccumulation SecondSecant SquareEndpointSecant
set_option maxHeartbeats 1800000

def center (q:ℕ):ℝ:=((q:ℝ)+1)⁻¹
def witnesses (q:ℕ) : Set ℂ := {z | ‖z‖≤1/2 ∧ ∃d:ℕ→ℤ,(∀n,|d n|≤(q:ℤ)^2) ∧
  RootSeries.integerDigitFunction d z=0 ∧ secantSeries d z=0 ∧
  (d 0≠2*(q:ℤ)+1 ∨ (series d z (center q:ℂ)).re≤0)}

theorem center_bounds {q:ℕ} (hq:3≤q) : 0<center q ∧ center q≤1/4 := by
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  constructor
  · dsimp [center]; positivity
  · calc
      center q ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1/4 := by norm_num

theorem witnesses_closed {q:ℕ} (hq:3≤q) : IsClosed (witnesses q) := by
  have hh:(0:ℤ)≤(q:ℤ)^2 := sq_nonneg _
  have ht:‖(center q:ℂ)‖≤1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (center_bounds hq).1]
    linarith [(center_bounds hq).2]
  letI : CompactSpace (closedBall (0:ℂ) (1/2:ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (1/2:ℝ))
  let X := DigitSpace ((q:ℤ)^2)×closedBall (0:ℂ) (1/2:ℝ)
  have hd n : Continuous (fun x:X=>(x.1 n).val) :=
    continuous_subtype_val.comp ((continuous_apply n).comp continuous_fst)
  have hp0 : IsClosed {x:X | (x.1 0).val≠2*(q:ℤ)+1} :=
    (isClosed_discrete {a:ℤ | a≠2*(q:ℤ)+1}).preimage (hd 0)
  have hQ : Continuous (fun x:X=>(series (fun n=>(x.1 n).val) x.2.val (center q:ℂ)).re) :=
    Complex.continuous_re.comp (series_joint_continuous hh (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1) ht)
  have hc : IsCompact {x:X | diskSeries ((q:ℤ)^2) (1/2) x=0 ∧
      secantSeries (fun n=>(x.1 n).val) x.2.val=0 ∧
      ((x.1 0).val≠2*(q:ℤ)+1 ∨ (series (fun n=>(x.1 n).val) x.2.val (center q:ℂ)).re≤0)} :=
    ((isClosed_eq (diskSeries_continuous hh (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)) continuous_const).inter
      ((isClosed_eq (secantSeries_joint_continuous hh (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)) continuous_const).inter
          (hp0.union (isClosed_le hQ continuous_const)))).isCompact
  have hi := hc.image (continuous_subtype_val.comp continuous_snd)
  have heq : (fun x:X=>x.2.val) '' {x:X | diskSeries ((q:ℤ)^2) (1/2) x=0 ∧
      secantSeries (fun n=>(x.1 n).val) x.2.val=0 ∧
      ((x.1 0).val≠2*(q:ℤ)+1 ∨ (series (fun n=>(x.1 n).val) x.2.val (center q:ℂ)).re≤0)}=witnesses q := by
    ext z
    constructor
    · rintro ⟨⟨d,w⟩,hw,rfl⟩
      exact ⟨by simpa only [mem_closedBall,dist_zero_right] using w.property,
        (fun n=>(d n).val),(fun n=>digit_abs_le (d n)),hw⟩
    · rintro ⟨hz,d,hb,hv,hs,hp⟩
      let ds : DigitSpace ((q:ℤ)^2) := fun n=>⟨d n,abs_le.mp (hb n)⟩
      exact ⟨(ds,⟨z,by simpa using hz⟩),⟨hv,hs,hp⟩,rfl⟩
  change IsCompact ((fun x:X=>x.2.val) '' _) at hi
  rw [heq] at hi
  exact hi.isClosed

theorem center_not_mem {q:ℕ} (hq:3≤q) : (center q:ℂ)∉witnesses q := by
  rintro ⟨_,d,hd,hv,hs,hp⟩
  have ht:|center q|<1 := by rw [abs_of_pos (center_bounds hq).1]; linarith [(center_bounds hq).2]
  have hsum := real_zero_secant_hasSum (sq_nonneg (q:ℤ)) hd ht hv hs
  have he := SquareEndpointRigidity.square_endpoint_digits hq hd hsum.1 hsum.2
  rcases hp with h0|hQ
  · exact h0 he.1
  · exact (not_le_of_gt (endpoint_second_secant_pos hq he.2)) hQ

theorem mem_witnesses_of_distinct {q:ℕ} (hq:3≤q) {d:ℕ→ℤ}
    (hd:∀n,|d n|≤(q:ℤ)^2) {z:ℂ} (hz:‖z‖≤1/2)
    (hne:z≠(center q:ℂ)) (hf:RootSeries.integerDigitFunction d z=0)
    (hs:secantSeries d z=0) : z∈witnesses q := by
  refine ⟨hz,d,hd,hf,hs,?_⟩
  by_cases h0:d 0=2*(q:ℤ)+1
  · right
    apply second_secant_nonpos_of_distinct (sq_nonneg (q:ℤ)) hd
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) ?_ hz hne hf hs
    · exact center_value_nonpos hq hd h0
    · rw [abs_of_pos (center_bounds hq).1]; linarith [(center_bounds hq).2]
  · exact Or.inl h0

theorem isolated_value_secant_zero {q:ℕ} (hq:3≤q) : ∃ε:ℝ,0<ε ∧
    ∀{z:ℂ},dist z (center q:ℂ)<ε → ∀{d:ℕ→ℤ},(∀n,|d n|≤(q:ℤ)^2) →
    RootSeries.integerDigitFunction d z=0 → secantSeries d z=0 → z=(center q:ℂ) := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (witnesses_closed hq).isOpen_compl
    (center q:ℂ) (center_not_mem hq)
  refine ⟨min ε (1/4),lt_min hε (by norm_num),?_⟩
  intro z hz d hd hv hs
  by_contra hne
  have hb:z∈ball (center q:ℂ) ε := hz.trans_le (min_le_left _ _)
  have hnorm:‖z‖≤1/2 := by
    have ht:‖(center q:ℂ)‖≤1/4 := by simpa [abs_of_pos (center_bounds hq).1] using (center_bounds hq).2
    have hh := norm_le_insert (center q:ℂ) z
    rw [norm_sub_rev] at hh
    have hdist:dist z (center q:ℂ)<1/4 := hz.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at hdist
    nlinarith
  exact hball hb (mem_witnesses_of_distinct hq hd hnorm hne hv hs)

end ArithmeticTopology.SquareEndpointWitnesses
#print axioms ArithmeticTopology.SquareEndpointWitnesses.center_bounds
#print axioms ArithmeticTopology.SquareEndpointWitnesses.witnesses_closed
#print axioms ArithmeticTopology.SquareEndpointWitnesses.center_not_mem
#print axioms ArithmeticTopology.SquareEndpointWitnesses.mem_witnesses_of_distinct
#print axioms ArithmeticTopology.SquareEndpointWitnesses.isolated_value_secant_zero
