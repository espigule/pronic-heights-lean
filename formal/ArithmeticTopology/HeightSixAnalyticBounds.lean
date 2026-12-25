import ArithmeticTopology.HeightSixAnalyticWords

/-! The normalized polynomial inequalities imply actual buffered word returns. -/
noncomputable section
namespace ArithmeticTopology.HeightSixAnalyticWords
open BivariateInteger Set HeightSixJetPerturbation HeightSixBufferedControl

private theorem normalized_bound {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : n ≤ 7)
    (u D R sign : ℝ)
    (h : sign*(denom x*u) ≤ x^(7-n)*
      (1000000*(x-1)^2*R+sign*1000000*D*(x-1)^2)) :
    sign*(x^n*u-D) ≤ R := by
  have hp : x^7 = x^(7-n)*x^n := by rw [←pow_add,Nat.sub_add_cancel hn]
  have hw : 0 < x^(7-n) := pow_pos (by linarith) _
  have hg : 0 < 1000000*(x-1)^2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  apply (mul_le_mul_left (mul_pos hw hg)).mp
  calc
    _ = sign*(denom x*u)-x^(7-n)*(sign*1000000*D*(x-1)^2) := by
      dsimp [denom]
      rw [hp]
      ring
    _ ≤ x^(7-n)*(1000000*(x-1)^2*R+sign*1000000*D*(x-1)^2)
        -x^(7-n)*(sign*1000000*D*(x-1)^2) := sub_le_sub_right h _
    _ = _ := by ring

theorem returnP_bound {x : ℝ} (hx : 1 < x) (ds : List ℤ) (hn : ds.length ≤ 7)
    (s : ℝ × ℝ) (sign : ℤ)
    (h : (sign:ℝ)*(denom x*s.1) ≤ ueval (returnP ds sign) x) :
    (sign:ℝ)*(CentralWords.run x s ds).1 ≤ 3/(x-1)-1/1000000 := by
  rw [word_formula]
  apply normalized_bound hx hn s.1 (ueval (dPoly ds) x) _ sign
  rw [eval_returnP] at h
  convert h using 1
  have hz : x-1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hz]
  ring

theorem returnV_bound {x : ℝ} (hx : 1 < x) (ds : List ℤ) (hn : ds.length ≤ 7)
    (s : ℝ × ℝ) (sign : ℤ)
    (h : ((sign*ds.length:ℤ):ℝ)*(denom x*s.1)+(sign:ℝ)*(denom x*s.2)
      ≤ ueval (returnV ds sign) x) :
    (sign:ℝ)*(CentralWords.run x s ds).2 ≤ 2/(x-1)^2-1/1000-1/1000000 := by
  rw [word_formula]
  apply normalized_bound hx hn ((ds.length:ℝ)*s.1+s.2) (ueval (ePoly ds) x) _ sign
  rw [eval_returnV] at h
  convert h using 1 <;> push_cast
  · ring
  · have hz : x-1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hz]
    ring

theorem normalized_return {x : ℝ} (hx : 1 < x) (ds : List ℤ) (hn : ds.length ≤ 7)
    (s : ℝ × ℝ)
    (hp : denom x*s.1 ≤ ueval (returnP ds 1) x)
    (hm : -(denom x*s.1) ≤ ueval (returnP ds (-1)) x)
    (vp : (ds.length:ℝ)*(denom x*s.1)+denom x*s.2 ≤ ueval (returnV ds 1) x)
    (vm : -(ds.length:ℝ)*(denom x*s.1)-(denom x*s.2) ≤ ueval (returnV ds (-1)) x) :
    ∀ t : ℝ × ℝ, close (1/1000000) t
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds s) → t ∈ K x := by
  have hpu := returnP_bound hx ds hn s 1 (by simpa using hp)
  have hpl := returnP_bound hx ds hn s (-1) (by simpa using hm)
  have hvu := returnV_bound hx ds hn s 1 (by simpa using vp)
  have hvl := returnV_bound hx ds hn s (-1) (by simpa using vm)
  norm_num at hpu hpl hvu hvl
  intro t ht
  rw [run_eq] at ht
  rcases ht with ⟨htp,htv⟩
  rw [abs_le] at htp htv
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem source_bounds {x : ℝ} (hx : 1 < x) {s : ℝ × ℝ} (hs : s ∈ K x) :
    denom x*s.1 ≤ ueval sourceP x ∧ -(denom x*s.1) ≤ ueval sourceP x ∧
      denom x*s.2 ≤ ueval sourceV x ∧ -(denom x*s.2) ≤ ueval sourceV x := by
  have hd := (denom_pos hx).le
  have hz : x-1 ≠ 0 := ne_of_gt (by linarith)
  rcases hs with ⟨hp,hv⟩
  rw [abs_le] at hp hv
  have ep : denom x*(3/(x-1)) = ueval sourceP x := by
    rw [eval_sourceP]
    dsimp [denom]
    field_simp [hz]
    ring
  have ev : denom x*(2/(x-1)^2-1/1000) = ueval sourceV x := by
    rw [eval_sourceV]
    dsimp [denom]
    field_simp [hz]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [←ep]; exact mul_le_mul_of_nonneg_left hp.2 hd
  · rw [←ep,←mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hp.1]) hd
  · rw [←ev]; exact mul_le_mul_of_nonneg_left hv.2 hd
  · rw [←ev,←mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hv.1]) hd

theorem compact_K (x : ℝ) : IsCompact (K x) := by
  have he : K x = Set.Icc (-3/(x-1),-(2/(x-1)^2-1/1000))
      (3/(x-1),2/(x-1)^2-1/1000) := by
    ext s
    simp only [K,Set.mem_setOf_eq,Set.mem_Icc,Prod.le_def,abs_le,neg_div]
    tauto
  rw [he]
  exact isCompact_Icc

theorem box_K {x : ℝ} (hx : (137:ℝ)/50 ≤ x) {s : ℝ × ℝ} (hs : s ∈ K x) : Box s := by
  have hp : 3/(x-1) ≤ (4:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hv : 2/(x-1)^2 ≤ (3:ℝ) := (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
  exact ⟨hs.1.trans hp,hs.2.trans (by linarith)⟩

end ArithmeticTopology.HeightSixAnalyticWords
#print axioms ArithmeticTopology.HeightSixAnalyticWords.returnP_bound
#print axioms ArithmeticTopology.HeightSixAnalyticWords.returnV_bound
#print axioms ArithmeticTopology.HeightSixAnalyticWords.normalized_return
#print axioms ArithmeticTopology.HeightSixAnalyticWords.source_bounds
#print axioms ArithmeticTopology.HeightSixAnalyticWords.compact_K
#print axioms ArithmeticTopology.HeightSixAnalyticWords.box_K
