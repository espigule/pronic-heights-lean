import ArithmeticTopology.HeightSixShortWordControl

/-! A weighted two-coordinate estimate handles the checked sixteen-digit
entry words while retaining the literal complex width10^-6. -/
noncomputable section
namespace ArithmeticTopology.HeightSixEntryPerturbation
open ParameterPersistence HeightSixJetPerturbation HeightSixBufferedControl
set_option maxHeartbeats 800000

def weightedClose (e : ℝ) (s t : ℝ × ℝ) : Prop :=
  |s.1-t.1| ≤ e ∧ |s.2-t.2| ≤ 4*e

theorem weighted_step {c : ℂ} (hl : (137:ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999:ℝ)/1000)
    (hy : |c.im| ≤ (1:ℝ)/1000000) {s t : ℝ × ℝ} {e : ℝ} (he : 0 ≤ e)
    (hc : weightedClose e s t) (ht : Box t) (d : ℤ) :
    weightedClose (4*e+3*c.im^2) (jetStep c d s) (InvariantOrbits.realStep c.re (d:ℝ) t) := by
  have hx : 0 < c.re := by linarith
  have ha : 0 ≤ c.im^2/c.re := div_nonneg (sq_nonneg _) hx.le
  have hy2 : c.im^2 ≤ (1:ℝ)/1000000000000 := by
    have hh := mul_self_le_mul_self (abs_nonneg c.im) hy
    nlinarith [sq_abs c.im]
  have ha1 : c.im^2/c.re ≤ c.im^2/2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    linarith
  have hpa : c.re+5*(c.im^2/c.re) ≤ 4 := by linarith
  have hva : 5*c.re+5*(c.im^2/c.re) ≤ 16 := by linarith
  have haf : 7*(c.im^2/c.re) ≤ 3*c.im^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hx]
    nlinarith [mul_nonneg (sq_nonneg c.im) (show 0 ≤ 3*c.re-7 by linarith)]
  have htv : |t.1-t.2| ≤ 7 := (abs_sub _ _).trans (by linarith [ht.1,ht.2])
  have hep : (jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1 =
      c.re*(s.1-t.1)+(c.im^2/c.re)*((s.1-t.1)-(s.2-t.2))+(c.im^2/c.re)*(t.1-t.2) := by
    dsimp [jetStep,InvariantOrbits.realStep]
    ring
  have hp : |(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1|
      ≤ (c.re+5*(c.im^2/c.re))*e+3*c.im^2 := by
    rw [hep]
    calc
      _ ≤ |c.re*(s.1-t.1)|+|(c.im^2/c.re)*((s.1-t.1)-(s.2-t.2))|
          +|(c.im^2/c.re)*(t.1-t.2)| := (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ = c.re*|s.1-t.1|+(c.im^2/c.re)*|(s.1-t.1)-(s.2-t.2)|
          +(c.im^2/c.re)*|t.1-t.2| := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg ha]
      _ ≤ c.re*e+(c.im^2/c.re)*(5*e)+(c.im^2/c.re)*7 := by
        apply add_le_add
        · apply add_le_add (mul_le_mul_of_nonneg_left hc.1 hx.le)
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hc.1,hc.2])) ha
        · exact mul_le_mul_of_nonneg_left htv ha
      _ ≤ _ := by nlinarith
  have hev : (jetStep c d s).2-(InvariantOrbits.realStep c.re (d:ℝ) t).2 =
      c.re*(s.2-t.2)+((jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1) := by
    dsimp [jetStep,InvariantOrbits.realStep]
    ring
  constructor
  · exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_right hpa he])
  · rw [hev]
    calc
      _ ≤ |c.re*(s.2-t.2)|+|(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1| := abs_add _ _
      _ = c.re*|s.2-t.2|+|(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1| := by
        rw [abs_mul,abs_of_pos hx]
      _ ≤ c.re*(4*e)+((c.re+5*(c.im^2/c.re))*e+3*c.im^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hc.2 hx.le) hp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hva he,sq_nonneg c.im]

theorem weighted_word {c : ℂ} (hl : (137:ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999:ℝ)/1000)
    (hy : |c.im| ≤ (1:ℝ)/1000000) (ds : List ℤ) {s t : ℝ × ℝ} {e : ℝ}
    (he : 0 ≤ e) (hc : weightedClose e s t)
    (hprefix : ∀ pre post : List ℤ, ds = pre++post →
      Box (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) pre t)) :
    weightedClose (4^ds.length*e+c.im^2*(4^ds.length-1))
      (InvariantOrbits.run (jetStep c) ds s)
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) ds t) := by
  induction ds generalizing s t e with
  | nil => simpa [InvariantOrbits.run,weightedClose] using hc
  | cons d ds ih =>
    have ht := hprefix [] (d::ds) rfl
    have hs := weighted_step hl hr hy he hc ht d
    have hh := ih (by positivity : 0 ≤ 4*e+3*c.im^2) hs (by
      intro pre post hsplit
      exact hprefix (d::pre) post (by simp [hsplit]))
    convert hh using 1
    simp only [List.length_cons,pow_succ,InvariantOrbits.run]
    ring

theorem entry_error16 {c : ℂ} (hl : (137:ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999:ℝ)/1000)
    (hy : |c.im| ≤ (1:ℝ)/1000000) (ds : List ℤ) (hn : ds.length ≤ 16)
    (hprefix : ∀ pre post : List ℤ, ds = pre++post →
      Box (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) pre (1,1))) :
    close (1/200) (InvariantOrbits.run (jetStep c) ds (1,1))
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) ds (1,1)) := by
  cases ds with
  | nil => norm_num [InvariantOrbits.run,close]
  | cons d ds =>
    have hn' : ds.length ≤ 15 := by simp only [List.length_cons] at hn; omega
    have hh := weighted_word hl hr hy ds (s:=jetStep c d (1,1))
      (t:=InvariantOrbits.realStep c.re (d:ℝ) (1,1)) (e:=0) (by norm_num)
      (by rw [initial_step]; simp [weightedClose]) (by
        intro pre post hsplit
        exact hprefix (d::pre) post (by simp [hsplit]))
    have hp : (4:ℝ)^ds.length ≤ 4^15 := pow_le_pow_right₀ (by norm_num) hn'
    have hp0 : 0 ≤ (4:ℝ)^ds.length-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hy2 : c.im^2 ≤ (1:ℝ)/1000000000000 := by
      have h := mul_self_le_mul_self (abs_nonneg c.im) hy
      nlinarith [sq_abs c.im]
    have hm := mul_le_mul hy2 (show (4:ℝ)^ds.length-1 ≤ 4^15-1 by linarith)
      hp0 (by norm_num : (0:ℝ) ≤ 1/1000000000000)
    norm_num at hm
    exact ⟨hh.1.trans (by nlinarith),hh.2.trans (by nlinarith)⟩

end ArithmeticTopology.HeightSixEntryPerturbation
#print axioms ArithmeticTopology.HeightSixEntryPerturbation.weighted_step
#print axioms ArithmeticTopology.HeightSixEntryPerturbation.weighted_word
#print axioms ArithmeticTopology.HeightSixEntryPerturbation.entry_error16
