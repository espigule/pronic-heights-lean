import ArithmeticTopology.HeightSixJetPerturbation

/-! Concrete finite-buffer hypotheses imply the literal compact complex width.
The grid data are separate: this module proves the analytic implication. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixBufferedControl
open ParameterPersistence HeightSixJetPerturbation
abbrev Digit := {d:ℤ // |d|≤6}
def Box (s:ℝ×ℝ) : Prop := |s.1|≤4 ∧ |s.2|≤3

/-- The box is backward invariant under every legal real digit. -/
theorem backward_step {x:ℝ} (hx:(137:ℝ)/50≤x) (s:ℝ×ℝ) {d:ℤ} (hd:|d|≤6)
    (ht:Box (InvariantOrbits.realStep x (d:ℝ) s)) : Box s := by
  have hx0:0<x := by linarith
  have hdR:|(d:ℝ)|≤6 := by exact_mod_cast hd
  have hp:|x*s.1|≤10 := by
    calc
      _ = |(InvariantOrbits.realStep x (d:ℝ) s).1+(d:ℝ)| := by congr 1;dsimp [InvariantOrbits.realStep];ring
      _ ≤ |(InvariantOrbits.realStep x (d:ℝ) s).1|+|(d:ℝ)| := abs_add _ _
      _ ≤ _ := by linarith [ht.1]
  have hv:|x*s.2|≤7 := by
    calc
      _ = |(InvariantOrbits.realStep x (d:ℝ) s).2-(InvariantOrbits.realStep x (d:ℝ) s).1| := by
        congr 1;dsimp [InvariantOrbits.realStep];ring
      _ ≤ |(InvariantOrbits.realStep x (d:ℝ) s).2|+|(InvariantOrbits.realStep x (d:ℝ) s).1| := abs_sub _ _
      _ ≤ _ := by linarith [ht.1,ht.2]
  rw [abs_mul,abs_of_pos hx0] at hp hv
  constructor
  · nlinarith [abs_nonneg s.1]
  · nlinarith [abs_nonneg s.2]

/-- Bounding a true word endpoint bounds its initial state. -/
theorem backward_word {x:ℝ} (hx:(137:ℝ)/50≤x) (ds:List ℤ)
    (hd:∀d∈ds,|d|≤6) (s:ℝ×ℝ)
    (ht:Box (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep x (d:ℝ)) ds s)) : Box s := by
  induction ds generalizing s with
  | nil => exact ht
  | cons d ds ih =>
    exact backward_step hx s (hd d (by simp))
      (ih (fun e hm=>hd e (by simp [hm])) _ ht)

/-- Every real entry prefix is bounded from the checked final entry alone. -/
theorem prefix_box {x:ℝ} (hx:(137:ℝ)/50≤x) (ds:List ℤ)
    (hd:∀d∈ds,|d|≤6)
    (ht:Box (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep x (d:ℝ)) ds (1,1)))
    (pre post:List ℤ) (hsplit:ds=pre++post) :
    Box (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep x (d:ℝ)) pre (1,1)) := by
  apply backward_word hx post
    (fun d hm=>hd d (by rw [hsplit];exact List.mem_append_right _ hm))
  rwa [hsplit,ParameterPersistence.run_append] at ht

/-- A strict perturbation of a point with a closed square buffer remains interior. -/
theorem interior_of_close {K:Set (ℝ×ℝ)} {s t:ℝ×ℝ} {η e:ℝ}
    (he:e<η) (hc:close e s t)
    (hbuffer:∀u:ℝ×ℝ,|u.1-t.1|≤η → |u.2-t.2|≤η → u∈K) : s∈interior K := by
  apply square_buffer_interior (sub_pos.mpr he)
  intro u hu hv
  apply hbuffer u
  · calc
      _ ≤ |u.1-s.1|+|s.1-t.1| := abs_sub_le _ _ _
      _ ≤ η := by linarith [hc.1]
  · calc
      _ ≤ |u.2-s.2|+|s.2-t.2| := abs_sub_le _ _ _
      _ ≤ η := by linarith [hc.2]

private theorem lift_word (ds:List ℤ) (hd:∀d∈ds,|d|≤6) :
    ∃es:List Digit,es.map Subtype.val=ds := by
  induction ds with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨es,he⟩:=ih (fun e hm=>hd e (by simp [hm]))
    exact ⟨⟨d,hd d (by simp)⟩::es,by simp [he]⟩

/-- Any actual compact one-step buffered certificate with grid mesh at most
21700 and entry length at most11 proves interior membership throughout the
literal vertical half-width10^-6. No complex orbit or prefix estimate is assumed. -/
theorem interior_of_buffered_certificate {c:ℂ}
    (hl:(137:ℝ)/50≤c.re) (hr:c.re≤(2999:ℝ)/1000) (hy:|c.im|≤(1:ℝ)/1000000)
    (K:Set (ℝ×ℝ)) (hK:IsCompact K) (hbox:∀s∈K,Box s)
    {η:ℝ} (hη:(1:ℝ)/21700≤η)
    (hreturn:∀s∈K,∃d:ℤ,|d|≤6 ∧ ∀t:ℝ×ℝ,
      |t.1-(InvariantOrbits.realStep c.re (d:ℝ) s).1|≤η →
      |t.2-(InvariantOrbits.realStep c.re (d:ℝ) s).2|≤η → t∈K)
    (ds:List ℤ) (hd:∀d∈ds,|d|≤6) (hlen:ds.length≤11)
    (hentry:∀t:ℝ×ℝ,
      |t.1-(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) ds (1,1)).1|≤η →
      |t.2-(InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) ds (1,1)).2|≤η → t∈K) :
    c∈interior (coreClosure 6) := by
  have hη0:0≤η := by linarith
  have htmem:InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep c.re (d:ℝ)) ds (1,1)∈K :=
    hentry _ (by simpa using hη0) (by simpa using hη0)
  have hprefix:=prefix_box hl ds hd (hbox _ htmem)
  have herr:=entry_error hl hr hy ds hlen hprefix
  have hent:=interior_of_close (by linarith : (1:ℝ)/25000<η) herr hentry
  obtain ⟨es,hes⟩:=lift_word ds hd
  have hc:1<‖c‖ := lt_of_lt_of_le (by linarith : 1<c.re) (Complex.re_le_norm c)
  apply FiniteWordPersistence.strict_jet_word_control_interior_core hc
    (ne_of_gt (by linarith : 0<c.re)) 6 (by norm_num) K hK ?_ es ?_
  · intro s hs
    obtain ⟨d,hadm,hbuf⟩:=hreturn s hs
    have hh:=step_error hl hr hy (by norm_num : (0:ℝ)≤0)
      (s:=s) (t:=s) (by simp [close]) (hbox s hs).1 (hbox s hs).2 d
    have hy2:c.im^2≤(1:ℝ)/1000000000000 := by
      have hy':=mul_self_le_mul_self (abs_nonneg c.im) hy
      nlinarith [sq_abs c.im]
    have hland:=interior_of_close (by linarith : 6*0+3*c.im^2<η) hh hbuf
    exact ⟨[⟨d,hadm⟩],by simp,by simpa [InvariantOrbits.run] using hland⟩
  · simpa only [← hes,ParameterPersistence.run_map] using hent

end ArithmeticTopology.HeightSixBufferedControl
#print axioms ArithmeticTopology.HeightSixBufferedControl.backward_step
#print axioms ArithmeticTopology.HeightSixBufferedControl.backward_word
#print axioms ArithmeticTopology.HeightSixBufferedControl.prefix_box
#print axioms ArithmeticTopology.HeightSixBufferedControl.interior_of_close
#print axioms ArithmeticTopology.HeightSixBufferedControl.interior_of_buffered_certificate
