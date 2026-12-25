import ArithmeticTopology.SecondSecantZero
import ArithmeticTopology.PronicEndpointSeries

/-! The isolated double zero at2 is not an actual accumulation of nonreal roots.
The proof uses a compact second divided difference and its sign, with no zero-count axiom. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.HeightTwoEndpointInactive
open MonicRootSeries RealAccumulation SecondSecant SecondSecantZero
set_option maxHeartbeats 1800000

def witnesses : Set ℂ := {z | ‖z‖≤3/4 ∧ ∃d : ℕ→ℤ,(∀n,|d n|≤2) ∧
  RootSeries.integerDigitFunction d z=0 ∧ secantSeries d z=0 ∧
  (d 0≠2 ∨ d 1≠2 ∨ (series d z (1/2:ℂ)).re≤0)}

private theorem witnesses_closed : IsClosed witnesses := by
  letI : CompactSpace (closedBall (0:ℂ) (3/4:ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (3/4:ℝ))
  let X := DigitSpace 2×closedBall (0:ℂ) (3/4:ℝ)
  have hd n : Continuous (fun x : X=>(x.1 n).val) :=
    continuous_subtype_val.comp ((continuous_apply n).comp continuous_fst)
  have hp0 : IsClosed {x : X | (x.1 0).val≠2} :=
    (isClosed_discrete {a : ℤ | a≠2}).preimage (hd 0)
  have hp1 : IsClosed {x : X | (x.1 1).val≠2} :=
    (isClosed_discrete {a : ℤ | a≠2}).preimage (hd 1)
  have hQ : Continuous (fun x : X=>(series (fun n=>(x.1 n).val) x.2.val (1/2:ℂ)).re) :=
    Complex.continuous_re.comp (series_joint_continuous (by norm_num : (0:ℤ)≤2)
      (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1) (by norm_num : ‖(1/2:ℂ)‖≤3/4))
  have hc : IsCompact {x : X | diskSeries 2 (3/4) x=0 ∧
      secantSeries (fun n=>(x.1 n).val) x.2.val=0 ∧
      ((x.1 0).val≠2 ∨ (x.1 1).val≠2 ∨ (series (fun n=>(x.1 n).val) x.2.val (1/2:ℂ)).re≤0)} :=
    ((isClosed_eq (diskSeries_continuous (by norm_num : (0:ℤ)≤2)
      (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)) continuous_const).inter
      ((isClosed_eq (secantSeries_joint_continuous (by norm_num : (0:ℤ)≤2)
        (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)) continuous_const).inter
          (hp0.union (hp1.union (isClosed_le hQ continuous_const))))).isCompact
  have hi := hc.image (continuous_subtype_val.comp continuous_snd)
  have heq : (fun x : X=>x.2.val) '' {x : X | diskSeries 2 (3/4) x=0 ∧
      secantSeries (fun n=>(x.1 n).val) x.2.val=0 ∧
      ((x.1 0).val≠2 ∨ (x.1 1).val≠2 ∨ (series (fun n=>(x.1 n).val) x.2.val (1/2:ℂ)).re≤0)}=witnesses := by
    ext z
    constructor
    · rintro ⟨⟨d,w⟩,hw,rfl⟩
      exact ⟨by simpa only [mem_closedBall,dist_zero_right] using w.property,
        (fun n=>(d n).val),(fun n=>digit_abs_le (d n)),hw⟩
    · rintro ⟨hz,d,hb,hv,hs,hp⟩
      let ds : DigitSpace 2 := fun n=>⟨d n,abs_le.mp (hb n)⟩
      exact ⟨(ds,⟨z,by simpa using hz⟩),⟨hv,hs,hp⟩,rfl⟩
  change IsCompact ((fun x : X=>x.2.val) '' _) at hi
  rw [heq] at hi
  exact hi.isClosed

/-- The isolated height-two double zero at the positive endpoint is inactive
for the actual nonreal-root closure. -/
theorem two_not_mem_core : (2:ℂ)∉coreClosure 2 := by
  intro hcore
  have hopen : IsOpen {w : ℂ | 1<‖w‖} := isOpen_lt continuous_const continuous_norm
  have hlocal : (2:ℂ)∈closure (nonrealRootSet 2∩{w : ℂ | 1<‖w‖}) :=
    hopen.closure_inter ⟨hcore,by norm_num⟩
  have himage := mem_closure_image (continuousAt_inv₀ (by norm_num : (2:ℂ)≠0)) hlocal
  have hin : (1/2:ℂ)∈closure
      ((Inv.inv '' (nonrealRootSet 2∩{w : ℂ | 1<‖w‖}))∩ball (0:ℂ) (3/4:ℝ)) := by
    have hh := isOpen_ball.closure_inter ⟨himage,show (2:ℂ)⁻¹∈ball 0 (3/4:ℝ) by norm_num [mem_ball,dist_zero_right]⟩
    simpa using hh
  have hsub : (Inv.inv '' (nonrealRootSet 2∩{w : ℂ | 1<‖w‖}))∩ball (0:ℂ) (3/4:ℝ)⊆witnesses := by
    rintro _ ⟨⟨w,⟨hw,hwext⟩,rfl⟩,hwball⟩
    obtain ⟨d,hd,hsum⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits
      (by norm_num : 1≤(2:ℕ)) hwext).mp (subset_closure hw.1)
    have hv : RootSeries.integerDigitFunction d w⁻¹=0 := by
      simp only [RootSeries.integerDigitFunction,hsum.tsum_eq,sub_self]
    have hn : ‖w⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hwext
    have hi : (w⁻¹).im≠0 := reciprocal_nonreal hw.2
    refine ⟨le_of_lt (by simpa only [mem_ball,dist_zero_right] using hwball),d,hd,hv,
      secantSeries_zero_of_nonreal_zero hd hn hi hv,?_⟩
    by_cases h0 : d 0=2
    · by_cases h1 : d 1=2
      · have hsign := second_secant_nonpos (by norm_num : (0:ℤ)≤2) hd
          (t:=1/2) (r:=3/4) (by norm_num) (by norm_num) (by norm_num [abs_div])
          (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hwball)) hi hv
          (by simpa using half_value_nonpos hd h0 h1)
        exact Or.inr (Or.inr (by simpa using hsign))
      · exact Or.inr (Or.inl h1)
    · exact Or.inl h0
  obtain ⟨_,d,hd,hv,hs,hp⟩ := (witnesses_closed.closure_subset_iff.mpr hsub) hin
  have hsum := real_zero_secant_hasSum (by norm_num : (0:ℤ)≤2) hd
    (r:=1/2) (by norm_num [abs_div]) (by simpa using hv) (by simpa using hs)
  have he := PronicEndpointSeries.height_two_endpoint_digits hd
    (by simpa using hsum.1) (by simpa using hsum.2)
  rcases hp with h0|h1|hQ
  · exact h0 he.1
  · exact h1 he.2.1
  · rw [endpoint_second_secant hd he.2.1 he.2.2] at hQ
    norm_num at hQ

end ArithmeticTopology.HeightTwoEndpointInactive
#print axioms ArithmeticTopology.HeightTwoEndpointInactive.two_not_mem_core
