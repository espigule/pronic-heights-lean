import ArithmeticTopology.CompactEntryChecker
import ArithmeticTopology.HeightTwoDiamond

/-! Rational interval certification of the actual limiting eight-suffix cover. -/
set_option maxHeartbeats 1600000
namespace ArithmeticTopology.HeightTwoLimitChecker
open CompactEntryChecker

def rhoLo : ℚ := 1839286755214161/1000000000000000
def rhoHi : ℚ := 1839286755214162/1000000000000000
def mu : ℚ := 223/46500

def rPoly : List ℚ := [rhoLo,rhoHi-rhoLo]
def rSq : List ℚ := affineMul rhoLo rhoHi rPoly
def cPoly : List ℚ := addPoly [16] (addPoly (scalePoly 52 rPoly) (scalePoly (-32) rSq))
def initial (t : ℚ) : List ℚ×List ℚ :=
  (addPoly [2] (scalePoly (-1) rSq),
   addPoly [5] (addPoly (scalePoly 2 rPoly)
     (addPoly (scalePoly (-2) rSq) (scalePoly (-t) cPoly))))
def margin (t : ℚ) (ds : List ℤ) (e f : ℚ) : List ℚ :=
  let s := runPoly rhoLo rhoHi (initial t) ds
  addPoly [1-mu]
    (addPoly (scalePoly (-2*f/3) s.1) (scalePoly (-5*e/7-7*f/15) s.2))
def endpointCheck (t : ℚ) (ds : List ℤ) : Bool :=
  decide (0<(enclosure (margin t ds 1 1)).1 ∧
    0<(enclosure (margin t ds 1 (-1))).1 ∧
    0<(enclosure (margin t ds (-1) 1)).1 ∧
    0<(enclosure (margin t ds (-1) (-1))).1)
def check (c : Cell) : Bool :=
  decide (c.a<c.b ∧ (∀d∈c.word,|d|≤2) ∧ c.word.length≤6) &&
    endpointCheck c.a c.word && endpointCheck c.b c.word

noncomputable section
def limitingState (r t : ℝ) : ℝ×ℝ :=
  (2-r^2,5+2*r-2*r^2-(16+52*r-32*r^2)*t)
def norm (s : ℝ×ℝ) : ℝ := |(HeightTwoDiamond.coord s).1|+|(HeightTwoDiamond.coord s).2|

private theorem eval_add (p q : List ℚ) (t : ℝ) :
    evalPoly (addPoly p q) t=evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Rat.cast_add]; ring
private theorem eval_scale (a : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (scalePoly a p) t=(a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Rat.cast_mul] at *; rw [ih]; ring
private theorem eval_affine (a b : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (affineMul a b p) t=((a:ℝ)+((b:ℝ)-a)*t)*evalPoly p t := by
  rw [affineMul,eval_add]
  simp only [evalPoly,Rat.cast_zero,zero_add,eval_scale,Rat.cast_sub]
  ring

private theorem initial_eval (t : ℚ) (u : ℝ) :
    (evalPoly (initial t).1 u,evalPoly (initial t).2 u)=
      limitingState ((rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u) t := by
  apply Prod.ext <;> dsimp [initial,limitingState]
  all_goals simp only [eval_add,eval_scale,rSq,eval_affine,rPoly,cPoly,evalPoly]
  all_goals push_cast; ring

private theorem margin_eval (t e f : ℚ) (ds : List ℤ) (u : ℝ) :
    evalPoly (margin t ds e f) u=1-(mu:ℝ)-
      (e:ℝ)*(HeightTwoDiamond.coord (CentralWords.run
        ((rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u)
        (limitingState ((rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u) t) ds)).1-
      (f:ℝ)*(HeightTwoDiamond.coord (CentralWords.run
        ((rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u)
        (limitingState ((rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u) t) ds)).2 := by
  have he := runPoly_eval rhoLo rhoHi (initial t) ds u
  rw [initial_eval] at he
  have hp := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp only at hp hv
  simp only [margin,eval_add,eval_scale,evalPoly,hp,hv]
  dsimp [HeightTwoDiamond.coord]
  push_cast
  ring

/-- Endpoint acceptance bounds the genuine suffix image for every real
parameter in the rational root bracket. -/
theorem endpoint_sound (t : ℚ) (ds : List ℤ) (hc : endpointCheck t ds=true)
    {r : ℝ} (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ)) :
    norm (CentralWords.run r (limitingState r t) ds)≤1-(mu:ℝ) := by
  obtain ⟨hpp,hpm,hmp,hmm⟩ := of_decide_eq_true hc
  obtain ⟨hu0,hu1,hcoord⟩ := BernsteinCertificate.affine_coordinate rhoLo rhoHi
    (by norm_num [rhoLo,rhoHi]) r hrl hrh
  let u : ℝ := (r-(rhoLo:ℝ))/((rhoHi:ℝ)-rhoLo)
  have he : (rhoLo:ℝ)+((rhoHi:ℝ)-rhoLo)*u=r := by simpa [u,BernsteinCertificate.affine] using hcoord
  have positive (e f : ℚ) (hm : 0<(enclosure (margin t ds e f)).1) :
      0<1-(mu:ℝ)-(e:ℝ)*(HeightTwoDiamond.coord (CentralWords.run r (limitingState r t) ds)).1-
        (f:ℝ)*(HeightTwoDiamond.coord (CentralWords.run r (limitingState r t) ds)).2 := by
    have hh : 0<evalPoly (margin t ds e f) u :=
      lt_of_lt_of_le (by exact_mod_cast hm) (enclosure_sound _ hu0 hu1).1
    rwa [margin_eval,he] at hh
  have h1 := positive 1 1 hpp
  have h2 := positive 1 (-1) hpm
  have h3 := positive (-1) 1 hmp
  have h4 := positive (-1) (-1) hmm
  norm_num only [Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul] at h1 h2 h3 h4
  unfold norm
  rcases le_total 0 (HeightTwoDiamond.coord (CentralWords.run r (limitingState r t) ds)).1 with ha|ha <;>
    rcases le_total 0 (HeightTwoDiamond.coord (CentralWords.run r (limitingState r t) ds)).2 with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]; linarith
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]; linarith
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]; linarith
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]; linarith

private theorem run_blend (r u : ℝ) (ds : List ℤ) (a b : ℝ×ℝ) :
    CentralWords.run r ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2) ds=
      ((1-u)*(CentralWords.run r a ds).1+u*(CentralWords.run r b ds).1,
       (1-u)*(CentralWords.run r a ds).2+u*(CentralWords.run r b ds).2) := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    simp only [CentralWords.run]
    have he : CentralWords.step r ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2) d=
        ((1-u)*(CentralWords.step r a d).1+u*(CentralWords.step r b d).1,
         (1-u)*(CentralWords.step r a d).2+u*(CentralWords.step r b d).2) := by
      apply Prod.ext <;> dsimp [CentralWords.step] <;> ring
    rw [he,ih]

private theorem norm_blend {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1) (a b : ℝ×ℝ) :
    norm ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2)≤(1-u)*norm a+u*norm b := by
  have he : HeightTwoDiamond.coord ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2)=
      ((1-u)*(HeightTwoDiamond.coord a).1+u*(HeightTwoDiamond.coord b).1,
       (1-u)*(HeightTwoDiamond.coord a).2+u*(HeightTwoDiamond.coord b).2) := by
    apply Prod.ext <;> dsimp [HeightTwoDiamond.coord] <;> ring
  unfold norm
  rw [he]
  dsimp only
  have h1 := abs_add ((1-u)*(HeightTwoDiamond.coord a).1) (u*(HeightTwoDiamond.coord b).1)
  have h2 := abs_add ((1-u)*(HeightTwoDiamond.coord a).2) (u*(HeightTwoDiamond.coord b).2)
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1-u),abs_of_nonneg hu0] at h1 h2
  nlinarith

/-- The endpoint checks cover the full closed phase cell by affine
interpolation of the actual suffix dynamics. -/
theorem check_sound (c : Cell) (hc : check c=true) {r t : ℝ}
    (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ))
    (hta : (c.a:ℝ)≤t) (htb : t≤(c.b:ℝ)) :
    HeightTwoDiamond.Admissible c.word ∧ c.word.length≤6 ∧
      norm (CentralWords.run r (limitingState r t) c.word)≤1-(mu:ℝ) := by
  obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hc,ha⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hab,hadm,hlen⟩ := of_decide_eq_true hc
  have hleft := endpoint_sound c.a c.word ha hrl hrh
  have hright := endpoint_sound c.b c.word hb hrl hrh
  obtain ⟨hu0,hu1,hcoord⟩ := BernsteinCertificate.affine_coordinate c.a c.b hab t hta htb
  let u : ℝ := (t-(c.a:ℝ))/((c.b:ℝ)-c.a)
  have he : (c.a:ℝ)+((c.b:ℝ)-c.a)*u=t := by simpa [u,BernsteinCertificate.affine] using hcoord
  have hstate : limitingState r t=
      ((1-u)*(limitingState r c.a).1+u*(limitingState r c.b).1,
       (1-u)*(limitingState r c.a).2+u*(limitingState r c.b).2) := by
    rw [←he]
    apply Prod.ext <;> dsimp [limitingState] <;> ring
  refine ⟨hadm,hlen,?_⟩
  rw [hstate,run_blend]
  calc
    _ ≤ (1-u)*norm (CentralWords.run r (limitingState r c.a) c.word)+
        u*norm (CentralWords.run r (limitingState r c.b) c.word) := norm_blend hu0 hu1 _ _
    _ ≤ (1-u)*(1-(mu:ℝ))+u*(1-(mu:ℝ)) := by gcongr; linarith
    _ = _ := by ring

end
end ArithmeticTopology.HeightTwoLimitChecker
#print axioms ArithmeticTopology.HeightTwoLimitChecker.endpoint_sound
#print axioms ArithmeticTopology.HeightTwoLimitChecker.check_sound
