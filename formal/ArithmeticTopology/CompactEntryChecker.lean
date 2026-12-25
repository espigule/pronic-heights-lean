import ArithmeticTopology.TerminalWedge
import ArithmeticTopology.BernsteinCertificate

/-! Exact rational certificates for actual parameter-dependent digit words.
A shifted power representation is reconstructed by the checker, and its signed
coefficient sums enclose every value on the entire closed unit interval. -/
namespace ArithmeticTopology.CompactEntryChecker
open CentralWords TerminalWedge TerminalRenewal

def addPoly : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::addPoly p q

def scalePoly (a : ℚ) (p : List ℚ) : List ℚ := p.map (a*·)
def affineMul (a b : ℚ) (p : List ℚ) : List ℚ :=
  addPoly (scalePoly a p) (0::scalePoly (b-a) p)

def stepPoly (a b : ℚ) (s : List ℚ × List ℚ) (d : ℤ) : List ℚ × List ℚ :=
  let p := addPoly (affineMul a b s.1) [-(d:ℚ)]
  (p,addPoly (affineMul a b s.2) p)

def runPoly (a b : ℚ) (s : List ℚ × List ℚ) : List ℤ → List ℚ × List ℚ
  | [] => s
  | d::ds => runPoly a b (stepPoly a b s d) ds

def low : List ℚ → ℚ
  | [] => 0
  | a::p => min 0 a + low p

def high : List ℚ → ℚ
  | [] => 0
  | a::p => max 0 a + high p

def enclosure : List ℚ → ℚ × ℚ
  | [] => (0,0)
  | a::p => (a+low p,a+high p)

structure Cell where
  a : ℚ
  b : ℚ
  word : List ℤ
  deriving DecidableEq

def cellCheck (c : Cell) : Bool :=
  let s := runPoly c.a c.b ([1],[1]) c.word
  let p := enclosure s.1
  let v := enclosure s.2
  decide (c.a < c.b ∧ 1 < c.a ∧ (∀ d ∈ c.word, -6 ≤ d ∧ d ≤ 6) ∧
    -(3/(c.b-1)) < p.1 ∧ p.2 < 3/(c.b-1) ∧
    -(2/(c.b-1)^2) < v.1 ∧ v.2 < 2/(c.b-1)^2)

noncomputable section

def evalPoly : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a::p,t => (a:ℝ)+t*evalPoly p t

private theorem eval_addPoly (p q : List ℚ) (t : ℝ) :
    evalPoly (addPoly p q) t = evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Rat.cast_add]; ring

private theorem eval_scalePoly (a : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (scalePoly a p) t = (a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Rat.cast_mul] at *; rw [ih]; ring

private theorem eval_affineMul (a b : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (affineMul a b p) t = ((a:ℝ)+((b:ℝ)-a)*t)*evalPoly p t := by
  rw [affineMul,eval_addPoly]
  simp only [evalPoly,Rat.cast_zero,zero_add,eval_scalePoly,Rat.cast_sub]
  ring

/-- Reconstruction commutes with the actual digit dynamics, at every real
parameter in the affine coordinate. -/
theorem runPoly_eval (a b : ℚ) (s : List ℚ × List ℚ) (ds : List ℤ) (t : ℝ) :
    (evalPoly (runPoly a b s ds).1 t,evalPoly (runPoly a b s ds).2 t) =
      run ((a:ℝ)+((b:ℝ)-a)*t) (evalPoly s.1 t,evalPoly s.2 t) ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [runPoly,ih,run]
    congr 1
    apply Prod.ext <;> simp only [stepPoly,step,eval_addPoly,eval_affineMul,evalPoly,
      Rat.cast_neg,Rat.cast_intCast,mul_zero,add_zero] <;> ring

private theorem low_nonpos (p : List ℚ) : low p ≤ 0 := by
  induction p with
  | nil => simp [low]
  | cons a p ih => dsimp [low]; exact add_nonpos (min_le_left _ _) ih

private theorem high_nonneg (p : List ℚ) : 0 ≤ high p := by
  induction p with
  | nil => simp [high]
  | cons a p ih => dsimp [high]; exact add_nonneg (le_max_left _ _) ih

private theorem signed_bounds (p : List ℚ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (low p:ℝ) ≤ evalPoly p t ∧ evalPoly p t ≤ (high p:ℝ) := by
  induction p with
  | nil => simp [low,high,evalPoly]
  | cons a p ih =>
    have hl : (low p:ℝ) ≤ 0 := by exact_mod_cast low_nonpos p
    have hu : 0 ≤ (high p:ℝ) := by exact_mod_cast high_nonneg p
    have hm0 := mul_le_mul_of_nonneg_left ih.1 ht0
    have hm1 := mul_le_mul_of_nonneg_left ih.2 ht0
    have hm2 := mul_le_mul_of_nonpos_right ht1 hl
    have hm3 := mul_le_mul_of_nonneg_right ht1 hu
    have ha0 : ((min 0 a:ℚ):ℝ) ≤ a := by exact_mod_cast min_le_right (0:ℚ) a
    have ha1 : (a:ℝ) ≤ ((max 0 a:ℚ):ℝ) := by exact_mod_cast le_max_right (0:ℚ) a
    push_cast at ha0 ha1
    dsimp [low,high,evalPoly]
    push_cast
    constructor <;> linarith

/-- Signed coefficient sums enclose the true polynomial on all of [0,1]. -/
theorem enclosure_sound (p : List ℚ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((enclosure p).1:ℝ) ≤ evalPoly p t ∧ evalPoly p t ≤ ((enclosure p).2:ℝ) := by
  cases p with
  | nil => simp [enclosure,evalPoly]
  | cons a p =>
    have h := signed_bounds p ht0 ht1
    have hl : (low p:ℝ) ≤ 0 := by exact_mod_cast low_nonpos p
    have hu : 0 ≤ (high p:ℝ) := by exact_mod_cast high_nonneg p
    have hm0 := mul_le_mul_of_nonneg_left h.1 ht0
    have hm1 := mul_le_mul_of_nonneg_left h.2 ht0
    have hm2 := mul_le_mul_of_nonpos_right ht1 hl
    have hm3 := mul_le_mul_of_nonneg_right ht1 hu
    dsimp [enclosure,evalPoly]
    push_cast
    constructor <;> linarith

/-- An accepted concrete cell supplies the displayed actual admissible word
and strict moving-rectangle bounds at every real point, including endpoints. -/
theorem cellCheck_sound (c : Cell) (hcheck : cellCheck c = true)
    {x : ℝ} (hxa : (c.a:ℝ) ≤ x) (hxb : x ≤ (c.b:ℝ)) :
    Admissible c.word ∧ |(run x (1,1) c.word).1| < 3/(x-1) ∧
      |(run x (1,1) c.word).2| < radiusV x := by
  have hc := of_decide_eq_true hcheck
  obtain ⟨hab,ha,hadm,hpl,hpu,hvl,hvu⟩ := hc
  let s := runPoly c.a c.b ([1],[1]) c.word
  let t := (x-(c.a:ℝ))/((c.b:ℝ)-c.a)
  obtain ⟨ht0,ht1,hcoord⟩ := BernsteinCertificate.affine_coordinate c.a c.b hab x hxa hxb
  have heval : ((c.a:ℝ)+((c.b:ℝ)-c.a)*t)=x := by
    simpa [BernsteinCertificate.affine,t] using hcoord
  have hs := runPoly_eval c.a c.b ([1],[1]) c.word t
  rw [heval] at hs
  simp only [evalPoly,Rat.cast_one,mul_zero,add_zero] at hs
  have hp := enclosure_sound s.1 ht0 ht1
  have hv := enclosure_sound s.2 ht0 ht1
  have hx : 0 < x-1 := by
    have hh : (1:ℝ)<c.a := by exact_mod_cast ha
    linarith
  have hb : 0 < (c.b:ℝ)-1 := by linarith
  have hpr : 3/((c.b:ℝ)-1) ≤ 3/(x-1) :=
    div_le_div_of_nonneg_left (by norm_num) hx (by linarith)
  have hvr : 2/((c.b:ℝ)-1)^2 ≤ 2/(x-1)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hx)
      (pow_le_pow_left₀ hx.le (by linarith) 2)
  have hplR : -(3/((c.b:ℝ)-1)) < ((enclosure s.1).1:ℝ) := by exact_mod_cast hpl
  have hpuR : ((enclosure s.1).2:ℝ) < 3/((c.b:ℝ)-1) := by exact_mod_cast hpu
  have hvlR : -(2/((c.b:ℝ)-1)^2) < ((enclosure s.2).1:ℝ) := by exact_mod_cast hvl
  have hvuR : ((enclosure s.2).2:ℝ) < 2/((c.b:ℝ)-1)^2 := by exact_mod_cast hvu
  refine ⟨hadm,?_,?_⟩
  · have he := congrArg Prod.fst hs
    change evalPoly s.1 t = (run x (1,1) c.word).1 at he
    rw [←he,abs_lt]
    constructor <;> linarith
  · have he := congrArg Prod.snd hs
    change evalPoly s.2 t = (run x (1,1) c.word).2 at he
    rw [←he,abs_lt]
    dsimp [radiusV]
    constructor <;> linarith

/-- A checked ordered rational partition covers every real parameter and
provides the actual legal entry word, with strict rectangle inequalities. -/
theorem checked_partition_entry (a b : ℚ) (hab : a < b) (cells : List Cell)
    (hchain : BernsteinCertificate.intervalChainCheck a b
      (cells.map (fun c => (c.a,c.b))) = true)
    (hchecks : cells.all cellCheck = true) {x : ℝ}
    (hxa : (a:ℝ) ≤ x) (hxb : x ≤ (b:ℝ)) :
    ∃ ds : List ℤ, Admissible ds ∧ |(run x (1,1) ds).1| < 3/(x-1) ∧
      |(run x (1,1) ds).2| < radiusV x := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed a b hab _ hchain x hxa hxb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact ⟨c.word,cellCheck_sound c ((List.all_eq_true.mp hchecks) c hc) hpl hpr⟩

end
end ArithmeticTopology.CompactEntryChecker

#print axioms ArithmeticTopology.CompactEntryChecker.runPoly_eval

#print axioms ArithmeticTopology.CompactEntryChecker.enclosure_sound

#print axioms ArithmeticTopology.CompactEntryChecker.cellCheck_sound

#print axioms ArithmeticTopology.CompactEntryChecker.checked_partition_entry
