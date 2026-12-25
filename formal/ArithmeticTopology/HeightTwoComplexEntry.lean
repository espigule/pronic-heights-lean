import ArithmeticTopology.HeightTwoComplexReturn
import ArithmeticTopology.FiniteJetPerturbation

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoComplexEntry
open HeightTwoDiamond HeightTwoDiamondTransfer WeightedJetPerturbation

private theorem lift_word (c:ℂ) (ds:List ℤ) (hd:Admissible ds) :
    ∃es:List HeightTwoStrictPersistence.Digit,es.length=ds.length ∧ ∀s:ℝ×ℝ,
      InvariantOrbits.run (fun d:HeightTwoStrictPersistence.Digit=>ParameterPersistence.jetStep c d.val) es s=
        jetRun c s ds := by
  induction ds with
  | nil => exact ⟨[],rfl,fun _=>rfl⟩
  | cons d ds ih =>
    obtain ⟨es,hlen,he⟩ := ih (fun e hm=>hd e (by simp [hm]))
    refine ⟨(⟨d,hd d (by simp)⟩:HeightTwoStrictPersistence.Digit)::es,by simpa using hlen,?_⟩
    intro s
    simp only [jetRun,InvariantOrbits.run] at he ⊢
    exact he _

/-- Actual strict complex entry and actual strict returns imply planar
interiority of the integer-polynomial core. -/
theorem interior_of_entry {c:ℂ} (hc:1<‖c‖) (hre:c.re≠0)
    (hreturn:∀s:ℝ×ℝ,diamond s→∃ds:List ℤ,Admissible ds ∧0<ds.length ∧
      InvariantOrbits.run (ParameterPersistence.jetStep c) ds s∈interior {t:ℝ×ℝ|diamond t})
    (ds:List ℤ) (hd:Admissible ds) (he:diamondSize (jetRun c (1,1) ds)<1) :
    c∈interior (coreClosure 2) := by
  obtain ⟨es,_,heq⟩ := lift_word c ds hd
  apply FiniteWordPersistence.strict_jet_word_control_interior_core hc hre 2 (by norm_num)
    {t:ℝ×ℝ|diamond t} (HeightTwoDiamondTopology.compact_sublevel 1) ?_ es ?_
  · intro s hs
    obtain ⟨ws,ha,hn,hret⟩ := hreturn s hs
    obtain ⟨us,hlen,hu⟩ := lift_word c ws ha
    refine ⟨us,?_,?_⟩
    · intro hnul
      rw [hnul] at hlen
      simp only [List.length_nil] at hlen
      omega
    · rw [hu]
      exact hret
  · rw [heq]
    exact HeightTwoDiamondTopology.strict_size_interior he

/-- A convenient coordinate version of the fixed-diamond gauge estimate. -/
theorem gauge_bound {s t:ℝ×ℝ} {E:ℝ} (hE:0≤E)
    (hp:|s.1-t.1|≤E) (hv:|s.2-t.2|≤E) :
    diamondSize s≤diamondSize t+4*E := by
  have hs : |(HeightTwoSuffixBounds.sv s).1-(HeightTwoSuffixBounds.sv t).1|≤2*E := by
    dsimp [HeightTwoSuffixBounds.sv]
    have he : s.1+s.2-(t.1+t.2)=(s.1-t.1)+(s.2-t.2) := by ring
    rw [he]
    exact (abs_add _ _).trans (by linarith)
  have hv' : |(HeightTwoSuffixBounds.sv s).2-(HeightTwoSuffixBounds.sv t).2|≤2*E := by
    dsimp [HeightTwoSuffixBounds.sv]
    linarith
  have hh := diamondSize_perturbation hs hv'
  linarith

end ArithmeticTopology.HeightTwoComplexEntry
#print axioms ArithmeticTopology.HeightTwoComplexEntry.interior_of_entry
#print axioms ArithmeticTopology.HeightTwoComplexEntry.gauge_bound
