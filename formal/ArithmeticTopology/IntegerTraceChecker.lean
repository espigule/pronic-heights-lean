import ArithmeticTopology.TraceCellChecker

/-! Homogeneous integer arithmetic for exact real-trace certificates.
Each cell clears its common positive endpoint denominator once. Iterates
carry their positive scale, so no rational normalization is needed inside
the numerical word checker. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.IntegerTraceChecker

def addPoly : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::addPoly p q

def scalePoly (a : ℤ) (p : List ℤ) : List ℤ := p.map (a*·)
def affineMul (a w : ℤ) (p : List ℤ) : List ℤ :=
  addPoly (scalePoly a p) (0::scalePoly w p)

structure State where
  scale : ℤ
  p : List ℤ
  v : List ℤ

def initial : State := ⟨1,[1],[1]⟩
def step (a w d : ℤ) (s : State) (digit : ℤ) : State :=
  let k := s.scale*d
  let p := addPoly (affineMul a w s.p) [-digit*k]
  ⟨k,p,addPoly (affineMul a w s.v) p⟩
def run (a w d : ℤ) (s : State) : List ℤ → State
  | [] => s
  | digit::ds => run a w d (step a w d s digit) ds

def negativeSum : List ℤ → ℤ
  | [] => 0
  | a::p => min 0 a+negativeSum p
def lower : List ℤ → ℤ
  | [] => 0
  | a::p => a+negativeSum p

structure Cell where
  a : ℤ
  b : ℤ
  den : ℤ
  word : List ℤ

def left (c : Cell) : ℚ := (c.a:ℚ)/c.den
def right (c : Cell) : ℚ := (c.b:ℚ)/c.den
def vMargin (h : ℕ) (c : Cell) (s : State) (sign : ℤ) : List ℤ :=
  addPoly (addPoly [(2*(h:ℤ)+1)*s.scale*c.den^2]
    (scalePoly (-2*s.scale*c.den) [c.a,c.b-c.a]))
    (scalePoly (2*sign) (affineMul c.a (c.b-c.a) (affineMul c.a (c.b-c.a) s.v)))
def sMargin (h : ℕ) (c : Cell) (s : State) (sign : ℤ) : List ℤ :=
  addPoly [(2*(h:ℤ)+1)*s.scale*c.den]
    (scalePoly (2*sign) (affineMul c.a (c.b-c.a) (addPoly s.p s.v)))

def check (h : ℕ) (c : Cell) : Bool :=
  let s := run c.a (c.b-c.a) c.den initial c.word
  decide (1 ≤ h ∧ 0 < c.den ∧ c.den < c.a ∧ c.a < c.b ∧
    c.b^2+2*c.b*c.den < (2*(h:ℤ)+1)*c.den^2 ∧
    (∀ digit ∈ c.word, |digit| ≤ (h:ℤ)) ∧
    0 < lower (vMargin h c s 1) ∧ 0 < lower (vMargin h c s (-1)) ∧
    0 < lower (sMargin h c s 1) ∧ 0 < lower (sMargin h c s (-1)))

noncomputable section
def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p,t => (a:ℝ)+t*evalPoly p t

private theorem eval_add (p q : List ℤ) (t : ℝ) :
    evalPoly (addPoly p q) t = evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Int.cast_add]; ring

private theorem eval_scale (a : ℤ) (p : List ℤ) (t : ℝ) :
    evalPoly (scalePoly a p) t = (a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Int.cast_mul] at *; rw [ih]; ring

private theorem eval_affine (a w : ℤ) (p : List ℤ) (t : ℝ) :
    evalPoly (affineMul a w p) t = ((a:ℝ)+(w:ℝ)*t)*evalPoly p t := by
  rw [affineMul,eval_add]
  simp only [evalPoly,Int.cast_zero,zero_add,eval_scale]
  ring

def Represents (s : State) (r : ℝ×ℝ) (t : ℝ) : Prop :=
  evalPoly s.p t=(s.scale:ℝ)*r.1 ∧ evalPoly s.v t=(s.scale:ℝ)*r.2

private theorem step_represents {a w d : ℤ} {x t : ℝ}
    (hcoord : (a:ℝ)+(w:ℝ)*t=(d:ℝ)*x) {s : State} {r : ℝ×ℝ}
    (hs : Represents s r t) (digit : ℤ) :
    Represents (step a w d s digit) (CentralWords.step x r digit) t := by
  rcases hs with ⟨hp,hv⟩
  constructor <;> simp only [step,eval_add,eval_scale,eval_affine,evalPoly,hp,hv,hcoord]
    <;> dsimp [CentralWords.step] <;> push_cast <;> ring

/-- Homogeneous integer recurrence represents the actual digit dynamics. -/
theorem run_represents {a w d : ℤ} {x t : ℝ}
    (hcoord : (a:ℝ)+(w:ℝ)*t=(d:ℝ)*x) (ds : List ℤ)
    {s : State} {r : ℝ×ℝ} (hs : Represents s r t) :
    Represents (run a w d s ds) (CentralWords.run x r ds) t := by
  induction ds generalizing s r with
  | nil => exact hs
  | cons digit ds ih =>
    exact ih (step_represents hcoord hs digit)

private theorem run_scale_pos {a w d : ℤ} (hd : 0 < d) (ds : List ℤ)
    {s : State} (hs : 0 < s.scale) : 0 < (run a w d s ds).scale := by
  induction ds generalizing s with
  | nil => exact hs
  | cons digit ds ih => exact ih (mul_pos hs hd)

private theorem negativeSum_nonpos (p : List ℤ) : negativeSum p ≤ 0 := by
  induction p with
  | nil => simp [negativeSum]
  | cons a p ih => exact add_nonpos (min_le_left _ _) ih

private theorem negativeSum_bound (p : List ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (negativeSum p:ℝ) ≤ evalPoly p t := by
  induction p with
  | nil => simp [negativeSum,evalPoly]
  | cons a p ih =>
    have hn : (negativeSum p:ℝ) ≤ 0 := by exact_mod_cast negativeSum_nonpos p
    have hm := mul_le_mul_of_nonneg_left ih ht0
    have ht := mul_le_mul_of_nonpos_right ht1 hn
    have ha : ((min 0 a:ℤ):ℝ) ≤ a := by exact_mod_cast min_le_right (0:ℤ) a
    simp only [negativeSum,evalPoly,Int.cast_add]
    nlinarith

/-- The integer signed-coefficient bound holds on the whole closed unit interval. -/
theorem lower_sound (p : List ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (lower p:ℝ) ≤ evalPoly p t := by
  cases p with
  | nil => simp [lower,evalPoly]
  | cons a p =>
    have hn : (negativeSum p:ℝ) ≤ 0 := by exact_mod_cast negativeSum_nonpos p
    have hm := mul_le_mul_of_nonneg_left (negativeSum_bound p ht0 ht1) ht0
    have ht := mul_le_mul_of_nonpos_right ht1 hn
    simp only [lower,evalPoly,Int.cast_add]
    nlinarith

private theorem vMargin_eval {h : ℕ} {c : Cell} {s : State} {r : ℝ×ℝ} {x t : ℝ}
    (hc : (c.a:ℝ)+((c.b:ℝ)-c.a)*t=(c.den:ℝ)*x)
    (hs : Represents s r t) (sign : ℤ) :
    evalPoly (vMargin h c s sign) t = (c.den:ℝ)^2*s.scale*
      (2*(h:ℝ)+1-2*x+(sign:ℝ)*2*x^2*r.2) := by
  rcases hs with ⟨hp,hv⟩
  simp only [vMargin,eval_add,eval_scale,eval_affine,evalPoly,Int.cast_sub,hv,hc]
  push_cast
  linear_combination -2*(s.scale:ℝ)*(c.den:ℝ)*hc

private theorem sMargin_eval {h : ℕ} {c : Cell} {s : State} {r : ℝ×ℝ} {x t : ℝ}
    (hc : (c.a:ℝ)+((c.b:ℝ)-c.a)*t=(c.den:ℝ)*x)
    (hs : Represents s r t) (sign : ℤ) :
    evalPoly (sMargin h c s sign) t = (c.den:ℝ)*s.scale*
      (2*(h:ℝ)+1+(sign:ℝ)*2*x*(r.1+r.2)) := by
  rcases hs with ⟨hp,hv⟩
  simp only [sMargin,eval_add,eval_scale,eval_affine,evalPoly,Int.cast_sub,hp,hv,hc]
  push_cast
  ring

/-- An integer certificate proves actual planar core interior, including cell endpoints. -/
theorem check_sound (h : ℕ) (c : Cell) (hcheck : check h c = true) {x : ℝ}
    (hxa : (left c:ℝ) ≤ x) (hxb : x ≤ (right c:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  obtain ⟨hh,hden,ha,hab,hroom,hadm,hvp,hvm,hsp,hsm⟩ := of_decide_eq_true hcheck
  have hd : (0:ℝ) < c.den := by exact_mod_cast hden
  have hba : (0:ℝ) < (c.b:ℝ)-c.a := by exact_mod_cast sub_pos.mpr hab
  simp only [left,right,Rat.cast_div,Rat.cast_intCast] at hxa hxb
  have hAx := (div_le_iff₀ hd).mp hxa
  have hBx := (le_div_iff₀ hd).mp hxb
  let t : ℝ := ((c.den:ℝ)*x-c.a)/((c.b:ℝ)-c.a)
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).2 (by nlinarith)
  have hcoord : (c.a:ℝ)+((c.b:ℝ)-c.a)*t=(c.den:ℝ)*x := by
    dsimp [t]
    field_simp [hba.ne']
  let s := run c.a (c.b-c.a) c.den initial c.word
  have hs : Represents s (CentralWords.run x (1,1) c.word) t := by
    apply run_represents (by simpa only [Int.cast_sub] using hcoord)
    constructor <;> simp [initial,evalPoly]
  have hscale : (0:ℝ) < s.scale := by
    exact_mod_cast run_scale_pos (a := c.a) (w := c.b-c.a) hden c.word (show 0 < initial.scale by decide)
  have hvfactor : 0 < (c.den:ℝ)^2*s.scale := mul_pos (sq_pos_of_pos hd) hscale
  have hsfactor : 0 < (c.den:ℝ)*s.scale := mul_pos hd hscale
  have positive (p : List ℤ) (hp : 0 < lower p) : 0 < evalPoly p t :=
    lt_of_lt_of_le (by exact_mod_cast hp) (lower_sound p ht0 ht1)
  have hvp' := positive _ hvp
  have hvm' := positive _ hvm
  have hsp' := positive _ hsp
  have hsm' := positive _ hsm
  rw [vMargin_eval hcoord hs] at hvp' hvm'
  rw [sMargin_eval hcoord hs] at hsp' hsm'
  have hvp'' := (mul_pos_iff_of_pos_left hvfactor).mp hvp'
  have hvm'' := (mul_pos_iff_of_pos_left hvfactor).mp hvm'
  have hsp'' := (mul_pos_iff_of_pos_left hsfactor).mp hsp'
  have hsm'' := (mul_pos_iff_of_pos_left hsfactor).mp hsm'
  have haR : (c.den:ℝ) < c.a := by exact_mod_cast ha
  have hx : 1 < x := (mul_lt_mul_left hd).mp (by nlinarith [hAx])
  have hx0 : 0 ≤ x := by linarith
  have hroomR : (c.b:ℝ)^2+2*(c.b:ℝ)*c.den < (2*(h:ℝ)+1)*(c.den:ℝ)^2 := by
    exact_mod_cast hroom
  have hbroom : ((c.b:ℝ)/c.den)^2+2*((c.b:ℝ)/c.den) < 2*(h:ℝ)+1 := by
    apply (mul_lt_mul_left (sq_pos_of_pos hd)).mp
    have he : (c.den:ℝ)^2*(((c.b:ℝ)/c.den)^2+2*((c.b:ℝ)/c.den)) =
        (c.b:ℝ)^2+2*(c.b:ℝ)*c.den := by field_simp [hd.ne']; ring
    rw [he]
    nlinarith
  have hsq := pow_le_pow_left₀ hx0 hxb 2
  apply TraceCellChecker.four_margin_interior hx h hh (by nlinarith) c.word hadm
  · simpa using hvp''
  · norm_num only [Int.cast_neg,Int.cast_one] at hvm''
    nlinarith
  · simpa using hsp''
  · norm_num only [Int.cast_neg,Int.cast_one] at hsm''
    nlinarith

/-- Exact adjacency of a finite rational chain plus integer cell checks
proves the full closed parameter interval lies in the actual core interior. -/
theorem checked_cover (h : ℕ) (a b : ℚ) (hab : a < b) (cells : List Cell)
    (hchain : BernsteinCertificate.intervalChainCheck a b
      (cells.map (fun c => (left c,right c))) = true)
    (hchecks : cells.all (check h) = true) {x : ℝ}
    (hxa : (a:ℝ) ≤ x) (hxb : x ≤ (b:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed a b hab _ hchain x hxa hxb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact check_sound h c ((List.all_eq_true.mp hchecks) c hc) hpl hpr

end
end ArithmeticTopology.IntegerTraceChecker
#print axioms ArithmeticTopology.IntegerTraceChecker.run_represents
#print axioms ArithmeticTopology.IntegerTraceChecker.lower_sound
#print axioms ArithmeticTopology.IntegerTraceChecker.check_sound
#print axioms ArithmeticTopology.IntegerTraceChecker.checked_cover
