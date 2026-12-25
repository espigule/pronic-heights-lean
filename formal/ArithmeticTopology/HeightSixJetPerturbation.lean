import ArithmeticTopology.FiniteWordPersistence
import ArithmeticTopology.CentralWords

/-! Quantitative perturbation in one real-coordinate system for all compact
height-six certificate bands. All bounds refer to the actual digit dynamics. -/
noncomputable section
namespace ArithmeticTopology.HeightSixJetPerturbation
open ParameterPersistence
set_option maxHeartbeats 800000

def close (e:ℝ) (s t:ℝ×ℝ) : Prop := |s.1-t.1|≤e ∧ |s.2-t.2|≤e

theorem step_error {c:ℂ} (hl:(137:ℝ)/50≤c.re) (hr:c.re≤(2999:ℝ)/1000)
    (hy:|c.im|≤(1:ℝ)/1000000) {s t:ℝ×ℝ} {e:ℝ} (he:0≤e)
    (hclose:close e s t) (htP:|t.1|≤4) (htV:|t.2|≤3) (d:ℤ) :
    close (6*e+3*c.im^2) (jetStep c d s) (InvariantOrbits.realStep c.re (d:ℝ) t) := by
  have hx:0<c.re := by linarith
  have ha:0≤c.im^2/c.re := div_nonneg (sq_nonneg _) hx.le
  have hy2:c.im^2≤(1:ℝ)/1000000000000 := by
    have hh:=mul_self_le_mul_self (abs_nonneg c.im) hy
    norm_num [sq_abs] at hh
    simpa only [pow_two] using hh
  have ha1:c.im^2/c.re≤c.im^2/2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    linarith
  have ha2:2*c.re+2*(c.im^2/c.re)≤6 := by linarith
  have ha6:7*(c.im^2/c.re)≤3*c.im^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hx]
    nlinarith [mul_nonneg (sq_nonneg c.im) (show 0≤3*c.re-7 by linarith)]
  have htv:|t.1-t.2|≤7 := (abs_sub _ _).trans (by linarith)
  have hp:|c.re*(s.1-t.1)+(c.im^2/c.re)*((s.1-t.1)-(s.2-t.2))+(c.im^2/c.re)*(t.1-t.2)|
      ≤ (c.re+2*(c.im^2/c.re))*e+3*c.im^2 := by
    calc
      _ ≤ |c.re*(s.1-t.1)|+|(c.im^2/c.re)*((s.1-t.1)-(s.2-t.2))|+
          |(c.im^2/c.re)*(t.1-t.2)| := (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ = c.re*|s.1-t.1|+(c.im^2/c.re)*|(s.1-t.1)-(s.2-t.2)|+
          (c.im^2/c.re)*|t.1-t.2| := by rw [abs_mul,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg ha]
      _ ≤ c.re*e+(c.im^2/c.re)*(2*e)+(c.im^2/c.re)*7 := by
        apply add_le_add
        · apply add_le_add (mul_le_mul_of_nonneg_left hclose.1 hx.le)
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hclose.1,hclose.2])) ha
        · exact mul_le_mul_of_nonneg_left htv ha
      _ ≤ _ := by nlinarith
  have hep:(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1=
      c.re*(s.1-t.1)+(c.im^2/c.re)*((s.1-t.1)-(s.2-t.2))+(c.im^2/c.re)*(t.1-t.2) := by
    dsimp [jetStep,InvariantOrbits.realStep];ring
  have hev:(jetStep c d s).2-(InvariantOrbits.realStep c.re (d:ℝ) t).2=
      c.re*(s.2-t.2)+((jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1) := by
    dsimp [jetStep,InvariantOrbits.realStep];ring
  constructor
  · rw [hep]
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_right ha2 he])
  · rw [hev]
    calc
      _ ≤ |c.re*(s.2-t.2)|+|(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1| := abs_add _ _
      _ = c.re*|s.2-t.2|+|(jetStep c d s).1-(InvariantOrbits.realStep c.re (d:ℝ) t).1| := by rw [abs_mul,abs_of_pos hx]
      _ ≤ c.re*e+((c.re+2*(c.im^2/c.re))*e+3*c.im^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hclose.2 hx.le) (by rwa [hep])
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha2 he]

/-- Exact absence of forcing at the common initial state. -/
theorem initial_step (c:ℂ) (d:ℤ) :
    jetStep c d (1,1)=InvariantOrbits.realStep c.re (d:ℝ) (1,1) := by
  simp [jetStep,InvariantOrbits.realStep]
  ring

/-- Quantitative propagation through an actual word with bounded real prefixes. -/
theorem word_error {c:ℂ} (hl:(137:ℝ)/50≤c.re) (hr:c.re≤(2999:ℝ)/1000)
    (hy:|c.im|≤(1:ℝ)/1000000) (ds:List ℤ) {s t:ℝ×ℝ} {e:ℝ}
    (he:0≤e) (hclose:close e s t)
    (hprefix:∀pre post:List ℤ,ds=pre++post →
      |(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) pre t).1|≤4 ∧
      |(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) pre t).2|≤3) :
    close (6^ds.length*e+3*c.im^2*(6^ds.length-1)/5)
      (InvariantOrbits.run (jetStep c) ds s)
      (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) ds t) := by
  induction ds generalizing s t e with
  | nil => simpa [InvariantOrbits.run] using hclose
  | cons d ds ih =>
    have ht:=hprefix [] (d::ds) rfl
    have hstep:=step_error hl hr hy he hclose ht.1 ht.2 d
    have hrest:=ih (by positivity : 0≤6*e+3*c.im^2) hstep (by
      intro pre post hsplit
      exact hprefix (d::pre) post (by simp [hsplit]))
    convert hrest using 1
    simp only [List.length_cons,pow_succ,InvariantOrbits.run]
    ring

/-- All actual words of length at most eleven have a common explicit
complex error bound. The first step from(1,1) is exactly unperturbed. -/
theorem entry_error {c:ℂ} (hl:(137:ℝ)/50≤c.re) (hr:c.re≤(2999:ℝ)/1000)
    (hy:|c.im|≤(1:ℝ)/1000000) (ds:List ℤ) (hlen:ds.length≤11)
    (hprefix:∀pre post:List ℤ,ds=pre++post →
      |(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) pre (1,1)).1|≤4 ∧
      |(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) pre (1,1)).2|≤3) :
    close ((1:ℝ)/25000) (InvariantOrbits.run (jetStep c) ds (1,1))
      (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) ds (1,1)) := by
  cases ds with
  | nil => norm_num [InvariantOrbits.run,close]
  | cons d ds =>
    have hn:ds.length≤10 := by simp only [List.length_cons] at hlen; omega
    have he:=word_error hl hr hy ds (s:=jetStep c d (1,1))
      (t:=InvariantOrbits.realStep c.re (d:ℝ) (1,1)) (e:=0) (by norm_num)
      (by rw [initial_step];simp [close]) (by
        intro pre post hsplit
        exact hprefix (d::pre) post (by simp [hsplit]))
    have hp:(6:ℝ)^ds.length≤6^10 := pow_le_pow_right₀ (by norm_num) hn
    have hp0:0≤(6:ℝ)^ds.length-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hy2:c.im^2≤(1:ℝ)/1000000000000 := by
      have hh:=mul_self_le_mul_self (abs_nonneg c.im) hy
      nlinarith [sq_abs c.im]
    have hmul:=mul_le_mul hy2 (show (6:ℝ)^ds.length-1≤6^10-1 by linarith)
      hp0 (by norm_num : (0:ℝ)≤1/1000000000000)
    norm_num at hmul
    constructor
    · exact he.1.trans (by nlinarith)
    · exact he.2.trans (by nlinarith)

end ArithmeticTopology.HeightSixJetPerturbation
#print axioms ArithmeticTopology.HeightSixJetPerturbation.step_error
#print axioms ArithmeticTopology.HeightSixJetPerturbation.initial_step

#print axioms ArithmeticTopology.HeightSixJetPerturbation.word_error
#print axioms ArithmeticTopology.HeightSixJetPerturbation.entry_error
