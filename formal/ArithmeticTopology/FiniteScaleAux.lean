import ArithmeticTopology.CentralWords
import ArithmeticTopology.CertificateInstances

/-! Parameter consequences and actual-digit perturbation transfer. -/
noncomputable section
namespace ArithmeticTopology.FiniteScaleAux
open CentralWords

/-- The phase hypotheses force the thin physical parameter box used by the
finite-scale certificates. All bounds hold for every M≥17. -/
theorem physical_parameter_bounds (x : ℝ) (M : ℕ)
    (hM : 17 ≤ M) (hxl : (2999:ℝ)/1000 ≤ x) (hxu : x < 3)
    (hTl : -(4:ℝ)/5 ≤ tParam x M) (hTu : tParam x M ≤ 0) :
    0 < delta x ∧ delta x ≤ 1/1000 ∧
    49/100 ≤ aParam x M ∧ aParam x M ≤ 1/2 ∧
    0 ≤ 1/2-aParam x M ∧ 1/2-aParam x M ≤ delta x/3 ∧
    delta x ≤ 1/(2*((2999:ℝ)/1000)^(M-1)) := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hdu : delta x ≤ 1/1000 := by dsimp [delta]; linarith
  have hpow : 0 < x^M := pow_pos hx0 M
  have h40 : (40:ℝ) ≤ x^M := by
    calc
      (40:ℝ) ≤ 2^6 := by norm_num
      _ ≤ x^6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      _ ≤ x^M := pow_le_pow_right₀ (by linarith) (by omega)
  have hau : aParam x M ≤ 1/2 := by
    dsimp [tParam] at hTu
    nlinarith
  have hal : 49/100 ≤ aParam x M := by
    dsimp [tParam] at hTl
    by_contra hn
    have ha : aParam x M < 49/100 := lt_of_not_ge hn
    nlinarith
  have he0 : 0 ≤ 1/2-aParam x M := by linarith
  have heT : (1/2-aParam x M)*x^M ≤ 2/5 := by
    dsimp [tParam] at hTl
    nlinarith
  have hpowid : delta x*x^M = x*aParam x M := by
    dsimp [aParam]
    have hp : x^M = x^(M-1)*x := by rw [←pow_succ]; congr 1; omega
    rw [hp]; ring
  have hlarge : (6:ℝ)/5 ≤ delta x*x^M := by
    rw [hpowid]
    nlinarith
  have heu : 1/2-aParam x M ≤ delta x/3 := by
    nlinarith
  have hbpos : 0 < ((2999:ℝ)/1000)^(M-1) := pow_pos (by norm_num) _
  have hb_le : ((2999:ℝ)/1000)^(M-1) ≤ x^(M-1) :=
    pow_le_pow_left₀ (by norm_num) hxl _
  have hdb : delta x * ((2999:ℝ)/1000)^(M-1) ≤ 1/2 := by
    have hmul := mul_le_mul_of_nonneg_left hb_le (le_of_lt hd)
    dsimp [aParam] at hau
    linarith
  have hD : delta x ≤ 1/(2*((2999:ℝ)/1000)^(M-1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  exact ⟨hd,hdu,hal,hau,he0,heu,hD⟩

open CertificateInstances

/-- A single genuine Jordan update is uniformly Lipschitz, including the
change in the parameter from 3 to x. -/
theorem step_error (x E : ℝ) (s t : ℝ × ℝ) (d : ℤ)
    (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hE : 0 ≤ E)
    (hp : |s.1-t.1| ≤ E) (hv : |s.2-t.2| ≤ E)
    (htp : |t.1| ≤ 3) (htv : |t.2| ≤ 3/2) :
    |(step x s d).1-(realStep t d).1| ≤ 6*E+(9/2)*delta x ∧
    |(step x s d).2-(realStep t d).2| ≤ 6*E+(9/2)*delta x := by
  have hd : 0 ≤ delta x := by dsimp [delta]; linarith
  obtain ⟨hpL,hpU⟩ := abs_le.mp hp
  obtain ⟨hvL,hvU⟩ := abs_le.mp hv
  obtain ⟨htpL,htpU⟩ := abs_le.mp htp
  obtain ⟨htvL,htvU⟩ := abs_le.mp htv
  have pL := mul_le_mul_of_nonneg_left hpL hx0
  have pU := mul_le_mul_of_nonneg_left hpU hx0
  have vL := mul_le_mul_of_nonneg_left hvL hx0
  have vU := mul_le_mul_of_nonneg_left hvU hx0
  have tpL := mul_le_mul_of_nonneg_left htpL hd
  have tpU := mul_le_mul_of_nonneg_left htpU hd
  have tvL := mul_le_mul_of_nonneg_left htvL hd
  have tvU := mul_le_mul_of_nonneg_left htvU hd
  have he := mul_le_mul_of_nonneg_right hx3 hE
  constructor <;> apply abs_le.mpr <;> constructor <;>
    dsimp [step, realStep, delta] at * <;> nlinarith

/-- Error propagation follows the actual list of digits. The reference
prefix bound is exactly the proposition produced by the frozen checker. -/
theorem run_error (x E : ℝ) (s t : ℝ × ℝ) (ds : List ℤ)
    (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hE : 0 ≤ E)
    (hp : |s.1-t.1| ≤ E) (hv : |s.2-t.2| ≤ E)
    (hpre : ∀ u ∈ prefixReal t ds, |u.1| ≤ 3 ∧ |u.2| ≤ 3/2) :
    |(run x s ds).1-(runReal t ds).1| ≤
      6^ds.length*E+(9/10)*(6^ds.length-1)*delta x ∧
    |(run x s ds).2-(runReal t ds).2| ≤
      6^ds.length*E+(9/10)*(6^ds.length-1)*delta x := by
  induction ds generalizing s t E with
  | nil => simpa [run,runReal] using And.intro hp hv
  | cons d ds ih =>
      have ht := hpre t (by simp [prefixReal])
      have hs := step_error x E s t d hx0 hx3 hE hp hv ht.1 ht.2
      have hd : 0 ≤ delta x := by dsimp [delta]; linarith
      have he' : 0 ≤ 6*E+(9/2)*delta x := by positivity
      have ht' : ∀ u ∈ prefixReal (realStep t d) ds, |u.1| ≤ 3 ∧ |u.2| ≤ 3/2 := by
        intro u hu
        exact hpre u (by simp only [prefixReal, List.mem_cons]; exact Or.inr hu)
      have hi := ih (6*E+(9/2)*delta x) (step x s d) (realStep t d) he' hs.1 hs.2 ht'
      have heq : 6^ds.length*(6*E+(9/2)*delta x)+(9/10)*(6^ds.length-1)*delta x =
          6^(d::ds).length*E+(9/10)*(6^(d::ds).length-1)*delta x := by
        simp only [List.length_cons,pow_succ]; ring
      simpa only [run,runReal,heq] using hi

theorem central_word_length (c : CentralCell) (hc : c ∈ centralCells) : c.word.length ≤ 4 := by
  have h : centralCells.all (fun c => decide (c.word.length ≤ 4)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

/-- Uniform perturbation estimate for every one of the actual eighteen
suffixes, on its own certified parameter interval. -/
theorem central_suffix_error (x : ℝ) (M : ℕ) (T : ℝ) (s : ℝ × ℝ)
    (c : CentralCell) (hc : c ∈ centralCells)
    (hx0 : 0 ≤ x) (hx3 : x ≤ 3)
    (hTl : (c.lo:ℝ) ≤ T) (hTu : T ≤ (c.hi:ℝ))
    (hp : |s.1-((familyState c.family).eval T).1| ≤ (10*(M:ℝ)+100)*delta x)
    (hv : |s.2-((familyState c.family).eval T).2| ≤ (10*(M:ℝ)+100)*delta x) :
    |(run x s c.word).1-(runReal ((familyState c.family).eval T) c.word).1| ≤
      (12960*(M:ℝ)+131000)*delta x ∧
    |(run x s c.word).2-(runReal ((familyState c.family).eval T) c.word).2| ≤
      (12960*(M:ℝ)+131000)*delta x := by
  have hd : 0 ≤ delta x := by dsimp [delta]; linarith
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have he : 0 ≤ (10*(M:ℝ)+100)*delta x := by positivity
  have hcert := checkCell_sound c T ((List.all_eq_true.mp centralCells_accepted) c hc) hTl hTu
  have herr := run_error x ((10*(M:ℝ)+100)*delta x) s ((familyState c.family).eval T)
    c.word hx0 hx3 he hp hv hcert.2.1
  have hpow : (6:ℝ)^c.word.length ≤ 1296 := by
    have h := pow_le_pow_right₀ (a := (6:ℝ)) (by norm_num) (central_word_length c hc)
    norm_num at h ⊢
    exact h
  have h1 := mul_le_mul_of_nonneg_right hpow he
  have h2 := mul_le_mul_of_nonneg_right hpow hd
  constructor <;> nlinarith [herr.1,herr.2]

end ArithmeticTopology.FiniteScaleAux

#print axioms ArithmeticTopology.FiniteScaleAux.physical_parameter_bounds
#print axioms ArithmeticTopology.FiniteScaleAux.step_error
#print axioms ArithmeticTopology.FiniteScaleAux.run_error
#print axioms ArithmeticTopology.FiniteScaleAux.central_word_length
#print axioms ArithmeticTopology.FiniteScaleAux.central_suffix_error
