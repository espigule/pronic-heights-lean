import ArithmeticTopology.WeightedJetPerturbation

set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.FiniteJetPerturbation
open CentralWords WeightedJetPerturbation

def PrefixBound (x B:ℝ) (ds:List ℤ) : Prop := ∀pre post:List ℤ,
  ds=pre++post → |(run x (1,1) pre).1|≤B ∧ |(run x (1,1) pre).2|≤B

/-- Exact accumulated perturbation for a word with uniformly bounded real
prefix states. No admissibility or cancellation is assumed by this lemma. -/
theorem weighted_bound {x y n B:ℝ} (hx:(5:ℝ)/3≤x) (hn:1≤n)
    (hy:n^2*y^2≤1) (hB:0≤B) (ds:List ℤ) (hb:PrefixBound x B ds) :
    error n (jetRun (⟨x,y⟩:ℂ) (1,1) ds) (run x (1,1) ds) ≤
      6*B*y^2*((x*(1+2/n))^ds.length-1) := by
  have hn0 : 0<n := by linarith
  have hx0 : 0<x := by linarith
  let g := x*(1+2/n)
  have hg : (5:ℝ)/3≤g := by
    have hgx : x≤g := by dsimp [g]; nlinarith [show 0≤2/n by positivity]
    exact hx.trans hgx
  have hg0 : 0≤g := by linarith
  induction ds using List.reverseRecOn with
  | nil => simp [jetRun,InvariantOrbits.run,run,error,weight]
  | append_singleton ds d ih =>
    have hbd : PrefixBound x B ds := by
      intro pre post he
      apply hb pre (post++[d])
      rw [he,List.append_assoc]
    have hs := hb ds [d] rfl
    have hstep := step_bound hx hn hy hB (run x (1,1) ds)
      (jetRun (⟨x,y⟩:ℂ) (1,1) ds) hs.1 hs.2 d
    have hmul := mul_le_mul_of_nonneg_left (ih hbd) hg0
    have hfloor : 4*B*y^2≤6*B*y^2*(g-1) := by
      have h0 : 0≤B*y^2 := by positivity
      nlinarith only [hg,h0]
    have he : 6*B*y^2*(g^(ds.length+1)-1)=
        g*(6*B*y^2*(g^ds.length-1))+6*B*y^2*(g-1) := by rw [pow_succ]; ring
    simp only [List.length_append,List.length_singleton,jetRun,ParameterPersistence.run_append,
      InvariantOrbits.run,run_append,run] at ⊢
    change error n (ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d
      (jetRun (⟨x,y⟩:ℂ) (1,1) ds)) (step x (run x (1,1) ds) d) ≤
      6*B*y^2*(g^(ds.length+1)-1)
    rw [he]
    exact hstep.trans (add_le_add hmul hfloor)

/-- The length-dependent Jordan factor costs only a fixed exponential
constant, rather than changing the exponential base. -/
theorem growth_bound {x r:ℝ} (hx:0≤x) (hxr:x≤r) (N:ℕ) :
    (x*(1+2/((N:ℝ)+1)))^N≤Real.exp 2*r^N := by
  have hr : 0≤r := hx.trans hxr
  have hn : (0:ℝ)<(N:ℝ)+1 := by positivity
  have ha : 0≤1+2/((N:ℝ)+1) := by positivity
  have hp : (1+2/((N:ℝ)+1))^N≤(Real.exp (2/((N:ℝ)+1)))^N :=
    pow_le_pow_left₀ ha (by simpa only [add_comm] using Real.add_one_le_exp (2/((N:ℝ)+1))) N
  have he : (Real.exp (2/((N:ℝ)+1)))^N≤Real.exp 2 := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    nlinarith
  rw [mul_pow]
  calc
    _ ≤ r^N*Real.exp 2 := mul_le_mul (pow_le_pow_left₀ hx hxr N) (hp.trans he)
      (pow_nonneg ha _) (pow_nonneg hr _)
    _ = _ := mul_comm _ _

/-- Uniform real prefix control yields the square-imaginary perturbation
bound used by the endpoint cusp, for the actual complex jet recurrence. -/
theorem coordinate_bound {x r y B:ℝ} (hx:(5:ℝ)/3≤x) (hxr:x≤r)
    (hB:0≤B) (ds:List ℤ) (hb:PrefixBound x B ds)
    (hy:((ds.length:ℝ)+1)^2*y^2≤1) :
    let C := 6*B*Real.exp 2*y^2*((ds.length:ℝ)+1)*r^ds.length
    |(jetRun (⟨x,y⟩:ℂ) (1,1) ds).1-(run x (1,1) ds).1|≤C ∧
    |(jetRun (⟨x,y⟩:ℂ) (1,1) ds).2-(run x (1,1) ds).2|≤C := by
  dsimp only
  let n : ℝ := (ds.length:ℝ)+1
  have hn : 1≤n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) ds.length]
  have hn0 : 0<n := by linarith
  have h := weighted_bound hx hn hy hB ds hb
  have hg := growth_bound (by linarith : 0≤x) hxr ds.length
  have hf : 0≤6*B*y^2 := by positivity
  have he : error n (jetRun (⟨x,y⟩:ℂ) (1,1) ds) (run x (1,1) ds)≤
      6*B*y^2*(Real.exp 2*r^ds.length) := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hf
    exact (sub_le_self _ zero_le_one).trans hg
  have hP : |(jetRun (⟨x,y⟩:ℂ) (1,1) ds).1-(run x (1,1) ds).1|≤
      error n (jetRun (⟨x,y⟩:ℂ) (1,1) ds) (run x (1,1) ds) := by
    dsimp [error,weight]
    exact le_add_of_nonneg_right (by positivity)
  have hV : |(jetRun (⟨x,y⟩:ℂ) (1,1) ds).2-(run x (1,1) ds).2|≤
      n*error n (jetRun (⟨x,y⟩:ℂ) (1,1) ds) (run x (1,1) ds) := by
    dsimp [error,weight]
    have h0 := abs_nonneg ((jetRun (⟨x,y⟩:ℂ) (1,1) ds).1-(run x (1,1) ds).1)
    field_simp
  have hC : 0≤6*B*y^2*(Real.exp 2*r^ds.length) := by
    have hr : 0≤r := by linarith
    positivity
  constructor
  · apply (hP.trans he).trans
    have hh : 6*B*y^2*(Real.exp 2*r^ds.length)≤n*(6*B*y^2*(Real.exp 2*r^ds.length)) := by nlinarith only [hn,hC]
    convert hh using 1
    dsimp [n]
    ring
  · apply hV.trans
    have hh := mul_le_mul_of_nonneg_left he hn0.le
    convert hh using 1
    dsimp [n]
    ring

end ArithmeticTopology.FiniteJetPerturbation
#print axioms ArithmeticTopology.FiniteJetPerturbation.weighted_bound
#print axioms ArithmeticTopology.FiniteJetPerturbation.growth_bound
#print axioms ArithmeticTopology.FiniteJetPerturbation.coordinate_bound
