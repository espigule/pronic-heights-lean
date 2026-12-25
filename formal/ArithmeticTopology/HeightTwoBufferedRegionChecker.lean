import ArithmeticTopology.HeightTwoStripChecker

/-! Soundness of exact rational polygon constraints for actual digit words. -/
namespace ArithmeticTopology.HeightTwoBufferedRegionChecker
open HeightTwoWordForms CompactEntryChecker HeightTwoDiamond CentralWords HeightTwoRegionChecker

def cutCheck (eps : ℚ) (n : ℕ) (lo hi : ℚ) (f : Form) (c : Cut) : Bool :=
  decide (f.a=c.a ∧ f.b=c.b ∧ c.c+eps≤
    (enclosure (shiftPoly (if c.reverse then hi else lo) (if c.reverse then lo else hi)
      (addPoly (monomial n 1) (scalePoly (-1) f.p)))).1)

def formsCheck (eps : ℚ) (n : ℕ) (lo hi : ℚ) : List Form → List Cut → Bool
  | [],[] => true
  | f::fs,c::cs => cutCheck eps n lo hi f c && formsCheck eps n lo hi fs cs
  | _,_ => false

def signedForms (ds : List ℤ) : List Form :=
  let s := wordForms ds
  [combine 1 1 s.1 s.2,combine 1 (-1) s.1 s.2,
   combine (-1) 1 s.1 s.2,combine (-1) (-1) s.1 s.2]

def regionCheck (eps lo hi : ℚ) (ds : List ℤ) (cs : List Cut) : Bool :=
  decide (lo<hi ∧ 0<lo ∧ (∀d∈ds,|d|≤2) ∧ 0<ds.length ∧ ds.length≤10) &&
    formsCheck eps ds.length lo hi (signedForms ds) cs

noncomputable section

def Satisfies (cs : List Cut) (u v : ℝ) : Prop :=
  ∀c∈cs,(c.a:ℝ)*u+(c.b:ℝ)*v≤c.c

/-- Every accepted polynomial constraint holds at every real parameter
in the entire closed rational band. -/
theorem cutCheck_sound (eps : ℚ) (n : ℕ) (lo hi : ℚ) (f : Form) (c : Cut)
    (hab : lo<hi) (hc : cutCheck eps n lo hi f c=true)
    {r u v : ℝ} (hl : (lo:ℝ)≤r) (hr : r≤(hi:ℝ))
    (hp : (c.a:ℝ)*u+(c.b:ℝ)*v≤c.c) : eval f r u v≤r^n-(eps:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hc
  obtain ⟨ht0,ht1,hcoord⟩ := BernsteinCertificate.affine_coordinate lo hi hab r hl hr
  let t := (r-(lo:ℝ))/((hi:ℝ)-lo)
  have hcoord' : (lo:ℝ)+((hi:ℝ)-lo)*t=r := by
    simpa [BernsteinCertificate.affine,t] using hcoord
  let p := addPoly (monomial n 1) (scalePoly (-1) f.p)
  have he : ((enclosure (shiftPoly (if c.reverse then hi else lo)
      (if c.reverse then lo else hi) p)).1:ℝ)≤r^n-evalPoly f.p r := by
    cases hcRev : c.reverse with
    | false =>
      simp only [hcRev,Bool.false_eq_true,ite_false]
      have he := (enclosure_sound (shiftPoly lo hi p) ht0 ht1).1
      rw [shiftPoly_eval,hcoord'] at he
      simpa only [p,eval_add,eval_monomial,eval_scale,Rat.cast_one,Rat.cast_neg,
        mul_one,neg_one_mul,sub_eq_add_neg] using he
    | true =>
      simp only [hcRev,ite_true]
      have he := (enclosure_sound (shiftPoly hi lo p)
        (show 0≤1-t by linarith) (show 1-t≤1 by linarith)).1
      have hrev : (hi:ℝ)+((lo:ℝ)-hi)*(1-t)=r := by nlinarith only [hcoord']
      rw [shiftPoly_eval,hrev] at he
      simpa only [p,eval_add,eval_monomial,eval_scale,Rat.cast_one,Rat.cast_neg,
        mul_one,neg_one_mul,sub_eq_add_neg] using he
  have hcR : (c.c:ℝ)+(eps:ℝ)≤((enclosure (shiftPoly (if c.reverse then hi else lo)
      (if c.reverse then lo else hi) p)).1:ℝ) := by exact_mod_cast hc
  unfold eval
  rw [ha,hb]
  linarith

/-- The list checker checks every displayed form, without assuming a
correct external association between words and half planes. -/
theorem formsCheck_sound (eps : ℚ) (n : ℕ) (lo hi : ℚ) (fs : List Form) (cs : List Cut)
    (hab : lo<hi) (hc : formsCheck eps n lo hi fs cs=true)
    {r u v : ℝ} (hl : (lo:ℝ)≤r) (hr : r≤(hi:ℝ)) (hp : Satisfies cs u v) :
    ∀f∈fs,eval f r u v≤r^n-(eps:ℝ) := by
  induction fs generalizing cs with
  | nil => simp
  | cons f fs ih =>
    cases cs with
    | nil => simp [formsCheck] at hc
    | cons c cs =>
      simp only [formsCheck,Bool.and_eq_true] at hc
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact cutCheck_sound eps n lo hi g c hab hc.1 hl hr (hp c (by simp))
      · exact ih cs hc.2 (fun c hm=>hp c (by simp [hm])) g hg

/-- A successful concrete region certificate implies the actual word
returns each point of that polygon into the closed diamond. -/
theorem regionCheck_sound (eps lo hi : ℚ) (heps : 0≤eps) (ds : List ℤ) (cs : List Cut)
    (hc : regionCheck eps lo hi ds cs=true)
    {r u v : ℝ} (hl : (lo:ℝ)≤r) (hr : r≤(hi:ℝ)) (hp : Satisfies cs u v) (hr1 : r≤1) :
    HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧ |(coord (run r⁻¹ (state u v) ds)).1|+|(coord (run r⁻¹ (state u v) ds)).2|≤1-(eps:ℝ) := by
  simp only [regionCheck,Bool.and_eq_true] at hc
  obtain ⟨hab,hlo,hadm,hn,hlen⟩ := of_decide_eq_true hc.1
  have hforms := formsCheck_sound eps ds.length lo hi (signedForms ds) cs hab hc.2 hl hr hp
  let s := wordForms ds
  have hpp : eval s.1 r u v+eval s.2 r u v≤r^ds.length-(eps:ℝ) := by
    have hh := hforms (combine 1 1 s.1 s.2) (by simp [signedForms,s])
    simpa only [eval_combine,Rat.cast_one,one_mul] using hh
  have hpm : eval s.1 r u v-eval s.2 r u v≤r^ds.length-(eps:ℝ) := by
    have hh := hforms (combine 1 (-1) s.1 s.2) (by simp [signedForms,s])
    simpa only [eval_combine,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,sub_eq_add_neg] using hh
  have hmp : -eval s.1 r u v+eval s.2 r u v≤r^ds.length-(eps:ℝ) := by
    have hh := hforms (combine (-1) 1 s.1 s.2) (by simp [signedForms,s])
    simpa only [eval_combine,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul] using hh
  have hmm : -eval s.1 r u v-eval s.2 r u v≤r^ds.length-(eps:ℝ) := by
    have hh := hforms (combine (-1) (-1) s.1 s.2) (by simp [signedForms,s])
    simpa only [eval_combine,Rat.cast_one,Rat.cast_neg,neg_one_mul,sub_eq_add_neg] using hh
  have habs : |eval s.1 r u v|+|eval s.2 r u v|≤r^ds.length-(eps:ℝ) := by
    rcases le_total 0 (eval s.1 r u v) with ha|ha <;>
      rcases le_total 0 (eval s.2 r u v) with hb|hb
    · simpa only [abs_of_nonneg ha,abs_of_nonneg hb] using hpp
    · simpa only [abs_of_nonneg ha,abs_of_nonpos hb,sub_eq_add_neg] using hpm
    · simpa only [abs_of_nonpos ha,abs_of_nonneg hb] using hmp
    · simpa only [abs_of_nonpos ha,abs_of_nonpos hb,sub_eq_add_neg] using hmm
  have hr0 : 0<r := lt_of_lt_of_le (by exact_mod_cast hlo) hl
  have hn0 : 0<r^ds.length := pow_pos hr0 _
  have he := wordForms_eval ds (ne_of_gt hr0) u v
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change eval s.1 r u v=_ at ha
  change eval s.2 r u v=_ at hb
  rw [ha,hb,abs_mul,abs_mul,abs_of_pos hn0] at habs
  refine ⟨hadm,hn,hlen,?_⟩
  have hp1 : r^ds.length≤1 := pow_le_one₀ hr0.le hr1
  have hepsR : (0:ℝ)≤eps := by exact_mod_cast heps
  have hh := mul_le_mul_of_nonneg_right hp1 hepsR
  apply (mul_le_mul_left hn0).mp
  nlinarith only [habs,hh]

end
end ArithmeticTopology.HeightTwoBufferedRegionChecker
#print axioms ArithmeticTopology.HeightTwoBufferedRegionChecker.cutCheck_sound
#print axioms ArithmeticTopology.HeightTwoBufferedRegionChecker.formsCheck_sound
#print axioms ArithmeticTopology.HeightTwoBufferedRegionChecker.regionCheck_sound
