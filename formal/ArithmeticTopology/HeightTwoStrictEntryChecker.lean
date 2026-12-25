import ArithmeticTopology.IntegerTraceChecker
import ArithmeticTopology.HeightTwoDiamondTransfer

/-! Exact integer checks for finite entry into the height-two diamond. -/
namespace ArithmeticTopology.HeightTwoStrictEntryChecker
open IntegerTraceChecker

def margin (s : State) (e f : ℤ) : List ℤ :=
  addPoly [105*s.scale]
    (addPoly (scalePoly (-70*f) s.p) (scalePoly (-75*e-49*f) s.v))

def check (c : Cell) : Bool :=
  let s := run c.a (c.b-c.a) c.den initial c.word
  decide (0<c.den ∧ c.a<c.b ∧ (∀d∈c.word, |d|≤2) ∧
    0<lower (margin s 1 1) ∧ 0<lower (margin s 1 (-1)) ∧
    0<lower (margin s (-1) 1) ∧ 0<lower (margin s (-1) (-1)))

noncomputable section
private theorem eval_add (p q : List ℤ) (t : ℝ) :
    evalPoly (addPoly p q) t=evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Int.cast_add]; ring

private theorem eval_scale (a : ℤ) (p : List ℤ) (t : ℝ) :
    evalPoly (scalePoly a p) t=(a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Int.cast_mul] at *; rw [ih]; ring

private theorem margin_eval {s : State} {r : ℝ×ℝ} {t : ℝ}
    (hs : Represents s r t) (e f : ℤ) :
    evalPoly (margin s e f) t=105*(s.scale:ℝ)*
      (1-(e:ℝ)*(HeightTwoDiamond.coord r).1-(f:ℝ)*(HeightTwoDiamond.coord r).2) := by
  obtain ⟨hp,hv⟩ := hs
  simp only [margin,eval_add,eval_scale,evalPoly,hp,hv]
  dsimp [HeightTwoDiamond.coord]
  push_cast
  ring

private theorem scale_pos {a w d : ℤ} (hd : 0<d) (ds : List ℤ)
    {s : State} (hs : 0<s.scale) : 0<(run a w d s ds).scale := by
  induction ds generalizing s with
  | nil => exact hs
  | cons digit ds ih => exact ih (mul_pos hs hd)

/-- Four signed diamond margins control the absolute-value norm. -/
theorem diamond_of_four {u v : ℝ} (hpp : 0<1-u-v) (hpm : 0<1-u+v)
    (hmp : 0<1+u-v) (hmm : 0<1+u+v) : |u|+|v|<1 := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv]; linarith
  · rw [abs_of_nonneg hu,abs_of_nonpos hv]; linarith
  · rw [abs_of_nonpos hu,abs_of_nonneg hv]; linarith
  · rw [abs_of_nonpos hu,abs_of_nonpos hv]; linarith

/-- Every accepted cell gives its literal admissible word entering the
actual diamond throughout the closed rational parameter interval. -/
theorem check_sound (c : Cell) (hc : check c=true) {x : ℝ}
    (hxa : (left c:ℝ)≤x) (hxb : x≤(right c:ℝ)) :
    HeightTwoDiamond.Admissible c.word ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x (1,1) c.word)<1 := by
  obtain ⟨hden,hab,hadm,hpp,hpm,hmp,hmm⟩ := of_decide_eq_true hc
  have hd : (0:ℝ)<c.den := by exact_mod_cast hden
  have hba : (0:ℝ)<(c.b:ℝ)-c.a := by exact_mod_cast sub_pos.mpr hab
  simp only [left,right,Rat.cast_div,Rat.cast_intCast] at hxa hxb
  have hAx := (div_le_iff₀ hd).mp hxa
  have hBx := (le_div_iff₀ hd).mp hxb
  let t : ℝ := ((c.den:ℝ)*x-c.a)/((c.b:ℝ)-c.a)
  have ht0 : 0≤t := div_nonneg (by nlinarith) hba.le
  have ht1 : t≤1 := (div_le_one hba).2 (by nlinarith)
  have hcoord : (c.a:ℝ)+((c.b:ℝ)-c.a)*t=(c.den:ℝ)*x := by
    dsimp [t]
    field_simp [hba.ne']
  let s := run c.a (c.b-c.a) c.den initial c.word
  have hs : Represents s (CentralWords.run x (1,1) c.word) t := by
    apply run_represents (by simpa only [Int.cast_sub] using hcoord)
    constructor <;> simp [initial,evalPoly]
  have hscale : (0:ℝ)<s.scale := by
    exact_mod_cast scale_pos (a:=c.a) (w:=c.b-c.a) hden c.word (show 0 < initial.scale by decide)
  have hf : 0<105*(s.scale:ℝ) := by positivity
  have positive (e f : ℤ) (hm : 0<lower (margin s e f)) :
      0<1-(e:ℝ)*(HeightTwoDiamond.coord (CentralWords.run x (1,1) c.word)).1-
        (f:ℝ)*(HeightTwoDiamond.coord (CentralWords.run x (1,1) c.word)).2 := by
    have hh : 0<evalPoly (margin s e f) t :=
      lt_of_lt_of_le (by exact_mod_cast hm) (lower_sound _ ht0 ht1)
    rw [margin_eval hs] at hh
    exact (mul_pos_iff_of_pos_left hf).mp hh
  refine ⟨hadm,?_⟩
  change |(HeightTwoDiamond.coord (CentralWords.run x (1,1) c.word)).1|+
    |(HeightTwoDiamond.coord (CentralWords.run x (1,1) c.word)).2|<1
  apply diamond_of_four
  · simpa using positive 1 1 hpp
  · simpa using positive 1 (-1) hpm
  · simpa using positive (-1) 1 hmp
  · simpa using positive (-1) (-1) hmm

/-- A checked rational partition supplies an actual finite entry word
for every parameter in its full closed interval. -/
theorem checked_cover (a b : ℚ) (hab : a<b) (cells : List Cell)
    (hchain : BernsteinCertificate.intervalChainCheck a b
      (cells.map (fun c => (left c,right c)))=true)
    (hchecks : cells.all check=true) {x : ℝ} (hxa : (a:ℝ)≤x) (hxb : x≤(b:ℝ)) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x (1,1) ds)<1 := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed a b hab _ hchain x hxa hxb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact ⟨c.word,check_sound c ((List.all_eq_true.mp hchecks) c hc) hpl hpr⟩

end
end ArithmeticTopology.HeightTwoStrictEntryChecker
#print axioms ArithmeticTopology.HeightTwoStrictEntryChecker.diamond_of_four
#print axioms ArithmeticTopology.HeightTwoStrictEntryChecker.check_sound
#print axioms ArithmeticTopology.HeightTwoStrictEntryChecker.checked_cover
