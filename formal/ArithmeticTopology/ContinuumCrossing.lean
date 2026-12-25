import ArithmeticTopology.PlanarCrossing
import ArithmeticTopology.PlanarNeighborhoods
import ArithmeticTopology.PlanarThickening

/-! Rectangle crossing for arbitrary compact connected plane sets. Connected
open thickenings provide paths; nonexpansive clipping keeps them in the rectangle
and in disjoint thickenings, contradicting the proved path-crossing theorem. -/

noncomputable section
open Set Metric
namespace ArithmeticTopology.ContinuumCrossing

/-- Compact connected sets touching opposite pairs of rectangle sides intersect.
No local path connectedness or nondegenerate side-length assumption is imposed
on the continua. -/
theorem continua_cross_in_rectangle {K L : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hKc : IsCompact K) (hLc : IsCompact L)
    (hK : IsConnected K) (hL : IsConnected L)
    (hKR : K ⊆ Set.Icc (a,c) (b,d)) (hLR : L ⊆ Set.Icc (a,c) (b,d))
    (hleft : ∃ p ∈ K, p.1 = a) (hright : ∃ p ∈ K, p.1 = b)
    (hbottom : ∃ p ∈ L, p.2 = c) (htop : ∃ p ∈ L, p.2 = d) :
    (K ∩ L).Nonempty := by
  by_contra hnone
  have hdisj : Disjoint K L := Set.disjoint_left.mpr
    (fun z hzK hzL => hnone ⟨z, hzK, hzL⟩)
  obtain ⟨ε, hε, hd⟩ := hdisj.exists_thickenings hKc hLc.isClosed
  obtain ⟨p0, hp0, hpa⟩ := hleft
  obtain ⟨p1, hp1, hpb⟩ := hright
  obtain ⟨q0, hq0, hqc⟩ := hbottom
  obtain ⟨q1, hq1, hqd⟩ := htop
  have hab : a ≤ b := by simpa [hpa] using (hKR hp0).2.1
  have hcd : c ≤ d := by simpa [hqc] using (hLR hq0).2.2
  let JP := PlanarThickening.joinedIn_thickening hK hε hp0 hp1
  let JQ := PlanarThickening.joinedIn_thickening hL hε hq0 hq1
  let p : PlanarCrossing.Interval → ℝ × ℝ := fun t =>
    PlanarNeighborhoods.rectangleClamp a b c d (JP.somePath t)
  let q : PlanarCrossing.Interval → ℝ × ℝ := fun t =>
    PlanarNeighborhoods.rectangleClamp a b c d (JQ.somePath t)
  have hp : Continuous p :=
    (PlanarNeighborhoods.lipschitz_rectangleClamp a b c d).continuous.comp JP.somePath.continuous
  have hq : Continuous q :=
    (PlanarNeighborhoods.lipschitz_rectangleClamp a b c d).continuous.comp JQ.somePath.continuous
  have hpbox : ∀ t, p t ∈ Set.Icc (a,c) (b,d) := fun t =>
    PlanarNeighborhoods.rectangleClamp_mem hab hcd (JP.somePath t)
  have hqbox : ∀ t, q t ∈ Set.Icc (a,c) (b,d) := fun t =>
    PlanarNeighborhoods.rectangleClamp_mem hab hcd (JQ.somePath t)
  have hpleft : (p PlanarCrossing.intervalZero).1 = a := by
    change (PlanarNeighborhoods.rectangleClamp a b c d (JP.somePath 0)).1 = a
    rw [JP.somePath.source, PlanarNeighborhoods.rectangleClamp_eq_of_mem (hKR hp0)]
    exact hpa
  have hpright : (p PlanarCrossing.intervalOne).1 = b := by
    change (PlanarNeighborhoods.rectangleClamp a b c d (JP.somePath 1)).1 = b
    rw [JP.somePath.target, PlanarNeighborhoods.rectangleClamp_eq_of_mem (hKR hp1)]
    exact hpb
  have hqbottom : (q PlanarCrossing.intervalZero).2 = c := by
    change (PlanarNeighborhoods.rectangleClamp a b c d (JQ.somePath 0)).2 = c
    rw [JQ.somePath.source, PlanarNeighborhoods.rectangleClamp_eq_of_mem (hLR hq0)]
    exact hqc
  have hqtop : (q PlanarCrossing.intervalOne).2 = d := by
    change (PlanarNeighborhoods.rectangleClamp a b c d (JQ.somePath 1)).2 = d
    rw [JQ.somePath.target, PlanarNeighborhoods.rectangleClamp_eq_of_mem (hLR hq1)]
    exact hqd
  obtain ⟨s, t, hst⟩ := PlanarCrossing.paths_cross_in_rectangle p q hp hq hpbox hqbox
    hpleft hpright hqbottom hqtop
  have hs : p s ∈ thickening ε K :=
    PlanarNeighborhoods.rectangleClamp_mem_thickening hKR (JP.somePath_mem s)
  have ht : q t ∈ thickening ε L :=
    PlanarNeighborhoods.rectangleClamp_mem_thickening hLR (JQ.somePath_mem t)
  exact Set.disjoint_left.mp hd hs (hst.symm ▸ ht)

end ArithmeticTopology.ContinuumCrossing

#print axioms ArithmeticTopology.ContinuumCrossing.continua_cross_in_rectangle
