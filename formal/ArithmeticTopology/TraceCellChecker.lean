import ArithmeticTopology.CompactEntryChecker
import ArithmeticTopology.ParameterPersistence

/-! A height-independent checker for literal integer-word trace cells.
The checker reconstructs the actual jet polynomial, encloses four strict
capture margins, and proves planar core interior on the entire closed cell. -/
namespace ArithmeticTopology.TraceCellChecker
open CompactEntryChecker

def vPoly (h : ℕ) (c : Cell) (sign : ℚ) : List ℚ :=
  let s := runPoly c.a c.b ([1],[1]) c.word
  addPoly (addPoly [2*h+1] (scalePoly (-2) [c.a,c.b-c.a]))
    (scalePoly (sign*2) (affineMul c.a c.b (affineMul c.a c.b s.2)))

def sPoly (h : ℕ) (c : Cell) (sign : ℚ) : List ℚ :=
  let s := runPoly c.a c.b ([1],[1]) c.word
  addPoly [2*h+1] (scalePoly (sign*2) (affineMul c.a c.b (addPoly s.1 s.2)))

def check (h : ℕ) (c : Cell) : Bool :=
  decide (1 ≤ h ∧ c.a < c.b ∧ 1 < c.a ∧ c.b^2+2*c.b < 2*h+1 ∧
    (∀ d ∈ c.word, |d| ≤ (h:ℤ)) ∧
    0 < (enclosure (vPoly h c 1)).1 ∧ 0 < (enclosure (vPoly h c (-1))).1 ∧
    0 < (enclosure (sPoly h c 1)).1 ∧ 0 < (enclosure (sPoly h c (-1))).1)

noncomputable section

private theorem eval_add (p q : List ℚ) (t : ℝ) :
    evalPoly (addPoly p q) t = evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Rat.cast_add]; ring

private theorem eval_scale (a : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (scalePoly a p) t = (a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Rat.cast_mul] at *; rw [ih]; ring

private theorem eval_affine (a b : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (affineMul a b p) t = ((a:ℝ)+((b:ℝ)-a)*t)*evalPoly p t := by
  rw [affineMul,eval_add]
  simp only [evalPoly,Rat.cast_zero,zero_add,eval_scale,Rat.cast_sub]
  ring

private theorem eval_vPoly (h : ℕ) (c : Cell) (sign : ℚ) (t : ℝ) :
    evalPoly (vPoly h c sign) t =
      2*(h:ℝ)+1-2*((c.a:ℝ)+((c.b:ℝ)-c.a)*t) +
      (sign:ℝ)*2*((c.a:ℝ)+((c.b:ℝ)-c.a)*t)^2 *
        (CentralWords.run ((c.a:ℝ)+((c.b:ℝ)-c.a)*t) (1,1) c.word).2 := by
  have he := congrArg Prod.snd (runPoly_eval c.a c.b ([1],[1]) c.word t)
  simp only [evalPoly,Rat.cast_one,mul_zero,add_zero] at he
  simp only [vPoly,eval_add,eval_scale,eval_affine]
  rw [he]
  simp only [evalPoly]
  push_cast
  ring

private theorem eval_sPoly (h : ℕ) (c : Cell) (sign : ℚ) (t : ℝ) :
    evalPoly (sPoly h c sign) t =
      2*(h:ℝ)+1+(sign:ℝ)*2*((c.a:ℝ)+((c.b:ℝ)-c.a)*t) *
        ((CentralWords.run ((c.a:ℝ)+((c.b:ℝ)-c.a)*t) (1,1) c.word).1+
         (CentralWords.run ((c.a:ℝ)+((c.b:ℝ)-c.a)*t) (1,1) c.word).2) := by
  have he := runPoly_eval c.a c.b ([1],[1]) c.word t
  simp only [evalPoly,Rat.cast_one,mul_zero,add_zero] at he
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  dsimp only at he1 he2
  simp only [sPoly,eval_add,eval_scale,eval_affine]
  rw [he1,he2]
  simp only [evalPoly]
  push_cast
  ring

/-- An ordinary finite integer word satisfying the real trace criterion is
already a legal word for the genuine planar-interior theorem. -/
theorem word_trace_interior {x : ℝ} (hx : 1 < x) (h : ℕ) (hh : 1 ≤ h)
    (hroom : x^2+2*x < 2*(h:ℝ)+1) (word : List ℤ)
    (hadm : ∀ d ∈ word, |d| ≤ (h:ℤ))
    (hV : |(CentralWords.run x (1,1) word).2| ≤ StripInvariance.tau h x x)
    (hS : |(CentralWords.run x (1,1) word).1+(CentralWords.run x (1,1) word).2|
      ≤ StripInvariance.sigma h x) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  let ds : List {d : ℤ // |d| ≤ (h:ℤ)} :=
    word.attach.map (fun d => ⟨d.val,hadm d.val d.property⟩)
  have hmap : ds.map Subtype.val = word := by simp [ds,List.map_map]
  have he : ∀ s : ℝ×ℝ,
      InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds s =
      CentralWords.run x s (ds.map Subtype.val) := by
    intro s
    induction ds generalizing s with
    | nil => rfl
    | cons d ds ih =>
      simp only [InvariantOrbits.run,List.map_cons,CentralWords.run]
      exact ih _
  rw [hmap] at he
  apply ParameterPersistence.real_jet_trace_entry_interior_core hx h hh hroom ds
  · simpa only [he] using hV
  · simpa only [he] using hS

/-- Four positive polynomial margins imply the actual strict trace bounds. -/
theorem four_margin_interior {x : ℝ} (hx : 1 < x) (h : ℕ) (hh : 1 ≤ h)
    (hroom : x^2+2*x < 2*(h:ℝ)+1) (word : List ℤ)
    (hadm : ∀ d ∈ word, |d| ≤ (h:ℤ))
    (hvp : 0 < 2*(h:ℝ)+1-2*x+2*x^2*(CentralWords.run x (1,1) word).2)
    (hvm : 0 < 2*(h:ℝ)+1-2*x-2*x^2*(CentralWords.run x (1,1) word).2)
    (hsp : 0 < 2*(h:ℝ)+1+2*x*((CentralWords.run x (1,1) word).1+(CentralWords.run x (1,1) word).2))
    (hsm : 0 < 2*(h:ℝ)+1-2*x*((CentralWords.run x (1,1) word).1+(CentralWords.run x (1,1) word).2)) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  have hx0 : 0 < x := by linarith
  have hdV : 0 < 2*x^2 := by positivity
  have hdS : 0 < 2*x := by positivity
  apply word_trace_interior hx h hh hroom word hadm
  · change |(CentralWords.run x (1,1) word).2| ≤ (2*(h:ℝ)+1-2*x)/(2*x^2)
    rw [abs_le]
    constructor
    · rw [← neg_div]
      apply (div_le_iff₀ hdV).2
      nlinarith
    · apply (le_div_iff₀ hdV).2
      nlinarith
  · change |(CentralWords.run x (1,1) word).1+(CentralWords.run x (1,1) word).2| ≤ (2*(h:ℝ)+1)/(2*x)
    rw [abs_le]
    constructor
    · rw [← neg_div]
      apply (div_le_iff₀ hdS).2
      nlinarith
    · apply (le_div_iff₀ hdS).2
      nlinarith

/-- Kernel acceptance of one rational cell proves actual planar interior,
including both rational endpoints. -/
theorem check_sound (h : ℕ) (c : Cell) (hc : check h c = true)
    {x : ℝ} (hxa : (c.a:ℝ) ≤ x) (hxb : x ≤ (c.b:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  obtain ⟨hh,hab,ha,hroom,hadm,hvp,hvm,hsp,hsm⟩ := of_decide_eq_true hc
  obtain ⟨ht0,ht1,hcoord⟩ := BernsteinCertificate.affine_coordinate c.a c.b hab x hxa hxb
  let t := (x-(c.a:ℝ))/((c.b:ℝ)-c.a)
  have heval : ((c.a:ℝ)+((c.b:ℝ)-c.a)*t)=x := by
    simpa [BernsteinCertificate.affine,t] using hcoord
  have positive (p : List ℚ) (hp : 0 < (enclosure p).1) : 0 < evalPoly p t := by
    have hpr : (0:ℝ) < (enclosure p).1 := by exact_mod_cast hp
    exact lt_of_lt_of_le hpr (enclosure_sound p ht0 ht1).1
  have hvp' := positive _ hvp
  have hvm' := positive _ hvm
  have hsp' := positive _ hsp
  have hsm' := positive _ hsm
  rw [eval_vPoly,heval] at hvp' hvm'
  rw [eval_sPoly,heval] at hsp' hsm'
  norm_num only [Rat.cast_one,Rat.cast_neg,mul_one,one_mul,neg_mul] at hvp' hvm' hsp' hsm'
  have haR : (1:ℝ) < c.a := by exact_mod_cast ha
  have hx : 1 < x := lt_of_lt_of_le haR hxa
  have hx0 : 0 < x := by linarith
  have hroomR : (c.b:ℝ)^2+2*(c.b:ℝ) < 2*(h:ℝ)+1 := by exact_mod_cast hroom
  have hsq : x^2 ≤ (c.b:ℝ)^2 := pow_le_pow_left₀ hx0.le hxb 2
  apply four_margin_interior hx h hh (by nlinarith) c.word hadm
  · simpa using hvp'
  · simpa only [neg_one_mul,sub_eq_add_neg] using hvm'
  · simpa using hsp'
  · simpa only [neg_one_mul,sub_eq_add_neg] using hsm'

/-- A checked rational chain has no unproved coverage premise: its Boolean
chain condition supplies the cell containing each real parameter. -/
theorem checked_cover (h : ℕ) (a b : ℚ) (hab : a < b) (cells : List Cell)
    (hchain : BernsteinCertificate.intervalChainCheck a b
      (cells.map (fun c => (c.a,c.b))) = true)
    (hchecks : cells.all (check h) = true) {x : ℝ}
    (hxa : (a:ℝ) ≤ x) (hxb : x ≤ (b:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed a b hab _ hchain x hxa hxb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact check_sound h c ((List.all_eq_true.mp hchecks) c hc) hpl hpr

end
end ArithmeticTopology.TraceCellChecker
#print axioms ArithmeticTopology.TraceCellChecker.word_trace_interior
#print axioms ArithmeticTopology.TraceCellChecker.four_margin_interior
#print axioms ArithmeticTopology.TraceCellChecker.check_sound
#print axioms ArithmeticTopology.TraceCellChecker.checked_cover
