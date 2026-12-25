import ArithmeticTopology.AntennaDeformation
import ArithmeticTopology.WholePlaneGeometry

noncomputable section
open Set
namespace ArithmeticTopology.ClosedAntennaDeformation
open AntennaRetraction AntennaDeformation Classification

theorem continuous {h : ℤ} {a : ℝ} (ha : 1<a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure h ↔ |x|≤a)) :
    ContinuousOn (homotopy h a) (Icc (0:ℝ) 1 ×ˢ closedExteriorRoots h) := by
  have hr : ContinuousOn (fun p:ℝ × ℂ =>retract h a p.2)
      (Icc (0:ℝ) 1 ×ˢ closedExteriorRoots h) :=
    (continuousOn_retract ha.le htrace).comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  have ht : Continuous (fun p:ℝ × ℂ =>(p.1:ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have hs : Continuous (fun p:ℝ × ℂ =>((1-p.1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
  exact (hs.continuousOn.mul continuous_snd.continuousOn).add (ht.continuousOn.mul hr)

theorem mem_closed {h : ℕ} (hh : 1≤h) {a : ℝ} (ha : 1<a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a))
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) {z:ℂ} (hz:z∈closedExteriorRoots (h:ℤ)) :
    homotopy (h:ℤ) a (t,z)∈closedExteriorRoots (h:ℤ) := by
  by_cases hc:z∈closedExteriorCore (h:ℤ)
  · rw [homotopy_fixes_core hc]; exact hz
  have hn : 1<‖z‖ := by
    apply lt_of_le_of_ne hz.2
    intro he
    apply hc
    exact ⟨interior_subset (WholePlaneGeometry.unit_circle_mem_interior_core hh he.symm),hz.2⟩
  have hm := homotopy_mem_exterior hh ha htrace ht ⟨hz.1,hn⟩
  exact ⟨hm.1,(show 1<‖homotopy (h:ℤ) a (t,z)‖ from hm.2).le⟩

theorem at_one {h : ℕ} {a : ℝ} (ha : 1<a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a))
    {z:ℂ} (hz:z∈closedExteriorRoots (h:ℤ)) :
    homotopy (h:ℤ) a (1,z)∈closedExteriorCore (h:ℤ) := by
  simpa [homotopy] using (show retract (h:ℤ) a z∈closedExteriorCore (h:ℤ) from by
    rw [←retract_image ha.le htrace]
    exact mem_image_of_mem _ hz)
end ArithmeticTopology.ClosedAntennaDeformation
#print axioms ArithmeticTopology.ClosedAntennaDeformation.continuous
#print axioms ArithmeticTopology.ClosedAntennaDeformation.mem_closed
#print axioms ArithmeticTopology.ClosedAntennaDeformation.at_one
