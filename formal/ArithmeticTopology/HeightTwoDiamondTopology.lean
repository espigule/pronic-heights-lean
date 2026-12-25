import ArithmeticTopology.HeightTwoDiamondTransfer
import ArithmeticTopology.FiniteWordPersistence
import Mathlib.Topology.Order.Compact

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoDiamondTopology
open HeightTwoDiamond HeightTwoDiamondTransfer

theorem continuous_size : Continuous diamondSize := by unfold diamondSize; fun_prop

theorem size_bounds {s : ℝ×ℝ} {R : ℝ} (hs : diamondSize s≤R) :
    |s.1|≤3*R ∧ |s.2|≤3*R := by
  have he : diamondSize s=|(coord s).1|+|(coord s).2| := rfl
  rw [he] at hs
  have hu : |(coord s).1|≤R := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hs
  have hv : |(coord s).2|≤R := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hs
  have hR : 0≤R := (abs_nonneg _).trans hu
  have hp : s.1=-49*(coord s).1/50+3*(coord s).2/2 := by dsimp [coord]; ring
  have hq : s.2=7*(coord s).1/5 := by dsimp [coord]; ring
  constructor
  · rw [hp]
    have ha := abs_add (-49*(coord s).1/50) (3*(coord s).2/2)
    norm_num [abs_div,abs_mul] at ha ⊢
    linarith
  · rw [hq]
    norm_num [abs_div,abs_mul]
    linarith

theorem compact_sublevel (R : ℝ) : IsCompact {s:ℝ×ℝ | diamondSize s≤R} := by
  have hc : IsClosed {s:ℝ×ℝ | diamondSize s≤R} := isClosed_le continuous_size continuous_const
  apply (isCompact_Icc : IsCompact (Icc (-3*R,-3*R) (3*R,3*R))).of_isClosed_subset hc
  intro s hs
  obtain ⟨hp,hv⟩ := size_bounds hs
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  exact ⟨⟨by change -3*R≤s.1; linarith,by change -3*R≤s.2; linarith⟩,⟨hp1,hv1⟩⟩

theorem strict_size_interior {s : ℝ×ℝ} (hs : diamondSize s<1) :
    s∈interior {t:ℝ×ℝ | diamond t} := by
  apply mem_interior.mpr
  refine ⟨{t:ℝ×ℝ | diamondSize t<1},?_,isOpen_lt continuous_size continuous_const,hs⟩
  intro t ht
  exact diamond_of_size ht.le

/-- Compactness converts an open neighborhood of the closed diamond into
one fixed enlargement in the diamond gauge. -/
theorem open_diamond_buffer {U : Set (ℝ×ℝ)} (hU : IsOpen U)
    (hcover : {s:ℝ×ℝ | diamond s}⊆U) :
    ∃eps:ℝ, 0<eps ∧ ∀s:ℝ×ℝ, diamondSize s≤1+eps→s∈U := by
  let K := {s:ℝ×ℝ | diamondSize s≤2}∩Uᶜ
  have hK : IsCompact K := (compact_sublevel 2).inter_right hU.isClosed_compl
  by_cases hne : K.Nonempty
  · obtain ⟨s,hs,hmin⟩ := hK.exists_isMinOn hne continuous_size.continuousOn
    have hs1 : 1<diamondSize s := by
      by_contra h
      exact hs.2 (hcover (diamond_of_size (le_of_not_gt h)))
    let eps := min 1 ((diamondSize s-1)/2)
    have heps : 0<eps := lt_min (by norm_num) (by linarith)
    refine ⟨eps,heps,?_⟩
    intro t ht
    by_contra htu
    have ht2 : diamondSize t≤2 := by
      have hb : eps≤1 := min_le_left _ _
      linarith
    have htK : t∈K := ⟨ht2,htu⟩
    have hst : diamondSize s≤diamondSize t := hmin htK
    have hb : eps≤(diamondSize s-1)/2 := min_le_right _ _
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro s hs
    by_contra hsu
    have hsk : s∈K := ⟨by change diamondSize s≤2; linarith,hsu⟩
    exact hne ⟨s,hsk⟩

end ArithmeticTopology.HeightTwoDiamondTopology
#print axioms ArithmeticTopology.HeightTwoDiamondTopology.continuous_size
#print axioms ArithmeticTopology.HeightTwoDiamondTopology.size_bounds
#print axioms ArithmeticTopology.HeightTwoDiamondTopology.compact_sublevel
#print axioms ArithmeticTopology.HeightTwoDiamondTopology.strict_size_interior
#print axioms ArithmeticTopology.HeightTwoDiamondTopology.open_diamond_buffer
