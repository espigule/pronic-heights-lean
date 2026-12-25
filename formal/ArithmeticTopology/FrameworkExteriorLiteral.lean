import ArithmeticTopology.GenericReciprocalLemma
import ArithmeticTopology.FullRootLocalConnectedness
import ArithmeticTopology.WholeRootConnectedness

noncomputable section
open Set
namespace ArithmeticTopology.FrameworkExteriorLiteral
open GenericReciprocalGeometry GenericReciprocalFamilies GenericReciprocalCollar
open GenericComponentConnectedness

/-- Removing the unit circle preserves connectedness when a full annular collar remains. -/
theorem open_exterior_connected {D : Set ℂ} (hD : Facts D) (hconn : IsConnected D)
    {b : ℝ} (hb : 1<b) (hcollar : ∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D) :
    IsConnected (D ∩ {z:ℂ | 1<‖z‖}) := by
  have he : IsConnected (GenericReciprocalGeometry.exterior D) := by
    rw [←GenericReciprocalLemma.fold_image_eq hD]
    exact hconn.image Classification.outwardFold (Classification.continuousOn_outwardFold hD.zero)
  apply ncard_eq_one_iff.mp
  change (components (openSide D)).ncard=1
  rw [GenericReciprocalCorrespondence.ncard_eq hD hb hcollar]
  exact ncard_eq_one_iff.mpr he

/-- Local connectedness passes to an actual relatively open subset. -/
theorem intersect_open_locallyConnected (D O : Set ℂ) (hD : LocallyConnectedSpace D)
    (hO : IsOpen O) : LocallyConnectedSpace (D ∩ O : Set ℂ) := by
  letI := hD
  have hopen : IsOpen ((Subtype.val : D → ℂ) ⁻¹' (D ∩ O)) := by
    convert hO.preimage continuous_subtype_val using 1
    ext z
    simp
  exact (Topology.IsOpenEmbedding.inclusion inter_subset_left hopen).locallyConnectedSpace

theorem open_exterior_locallyConnected {D : Set ℂ} (hD : LocallyConnectedSpace D) :
    LocallyConnectedSpace (D ∩ {z:ℂ | 1<‖z‖} : Set ℂ) :=
  intersect_open_locallyConnected D _ hD (isOpen_lt continuous_const continuous_norm)

private theorem root_conj {h : ℤ} {z : ℂ} (hz : z∈rootClosure h) :
    (starRingEnd ℂ) z∈rootClosure h := by
  have hi : (starRingEnd ℂ) '' rootSet h ⊆ rootSet h := by
    rintro _ ⟨w,hw,rfl⟩
    exact Classification.rootSet_conj_mem hw
  exact closure_mono hi (mem_closure_image Complex.continuous_conj.continuousAt hz)

private theorem nonzero_facts {h : ℕ} (hh : 1≤h) : Facts (rootClosure (h:ℤ) \ {0}) := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro z hz
    refine ⟨GeometricInputs.core_subset_rootClosure _
      (interior_subset (WholePlaneGeometry.unit_circle_mem_interior_core hh hz)),?_⟩
    simp only [mem_singleton_iff]
    intro he
    norm_num [he] at hz
  · intro z hz
    refine ⟨(rootClosure_inv_iff (h:ℤ) z).mpr hz.1,?_⟩
    simpa only [mem_singleton_iff,inv_eq_zero] using hz.2
  · intro z hz
    refine ⟨root_conj hz.1,?_⟩
    simpa only [mem_singleton_iff,map_eq_zero] using hz.2

theorem root_open_exterior_connected {h : ℕ} (hh : 1≤h) :
    IsConnected (rootClosure (h:ℤ) ∩ {z:ℂ | 1<‖z‖}) := by
  have hH : 1<(h:ℝ)+1 := by exact_mod_cast (show 1<h+1 by omega)
  have hb : 1<Real.sqrt ((h:ℝ)+1) := by
    have hs := Real.sq_sqrt (show 0≤(h:ℝ)+1 by positivity)
    nlinarith [Real.sqrt_nonneg ((h:ℝ)+1)]
  have hcollar : ∀z:ℂ,1<‖z‖ → ‖z‖<Real.sqrt ((h:ℝ)+1) →
      z∈rootClosure (h:ℤ) \ {0} := by
    intro z hz hzb
    have hlo : ((h:ℝ)+1)⁻¹<‖z‖^2 := by
      have hi := inv_lt_one_of_one_lt₀ hH
      nlinarith [norm_nonneg z]
    have hhi : ‖z‖^2<(h:ℝ)+1 := by
      have hs := Real.sq_sqrt (show 0≤(h:ℝ)+1 by positivity)
      nlinarith [norm_nonneg z,Real.sqrt_nonneg ((h:ℝ)+1)]
    refine ⟨WholePlaneGeometry.annulus_mem_rootClosure hh hlo hhi,?_⟩
    simp only [mem_singleton_iff]
    intro he
    norm_num [he] at hz
  have hc := open_exterior_connected (nonzero_facts hh)
    (WholeRootConnectedness.nonzero_rootClosure_connected hh) hb hcollar
  have he : (rootClosure (h:ℤ) \ {0}) ∩ {z:ℂ | 1<‖z‖} =
      rootClosure (h:ℤ) ∩ {z:ℂ | 1<‖z‖} := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1.1,hz.2⟩
    · rintro ⟨hz,hn⟩
      refine ⟨⟨hz,?_⟩,hn⟩
      simp only [mem_singleton_iff]
      intro he
      norm_num [he] at hn
  rwa [he] at hc

theorem root_open_exterior_locallyConnected {h : ℕ} (hh : 1≤h) :
    LocallyConnectedSpace (rootClosure (h:ℤ) ∩ {z:ℂ | 1<‖z‖} : Set ℂ) :=
  open_exterior_locallyConnected (FullRootLocalConnectedness.rootClosure_locallyConnected hh)

theorem nonzero_root_locallyConnected {h : ℕ} (hh : 1≤h) :
    LocallyConnectedSpace (rootClosure (h:ℤ) \ {0} : Set ℂ) := by
  have he : rootClosure (h:ℤ) \ {0} = rootClosure (h:ℤ) ∩ ({0}:Set ℂ)ᶜ := rfl
  rw [he]
  exact intersect_open_locallyConnected _ _
    (FullRootLocalConnectedness.rootClosure_locallyConnected hh) isClosed_singleton.isOpen_compl

end ArithmeticTopology.FrameworkExteriorLiteral
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.open_exterior_connected
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.intersect_open_locallyConnected
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.open_exterior_locallyConnected
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.root_open_exterior_connected
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.root_open_exterior_locallyConnected
#print axioms ArithmeticTopology.FrameworkExteriorLiteral.nonzero_root_locallyConnected
