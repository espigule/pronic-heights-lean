import ArithmeticTopology.PronicSuffixBounds

noncomputable section
namespace ArithmeticTopology.PronicShortSuffix
open CentralWords PronicSuffixStability

private theorem weaken {E F : ℝ} {s t : ℝ×ℝ} (he : TraceError E s t) (hEF : E≤F) :
    TraceError F s t := ⟨he.1.trans hEF,he.2.trans hEF⟩

theorem short_suffix_error {x q D E c : ℝ} {s t : ℝ×ℝ} (ds : List ℤ)
    (hq : 0≤q) (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D) (hc0 : 0≤c)
    (he : TraceError E s t) (hc : TraceBound (c*q) t)
    (hlen : ds.length≤2) (hd : ∀d∈ds,|(d:ℝ)|≤q^2) :
    TraceError (q^ds.length*(5*E+(10*c+3)*D)) (run x s ds) (run q t ds) := by
  have hE : 0≤E := (abs_nonneg _).trans he.1
  have hDD : 0≤D := (abs_nonneg _).trans hD
  cases ds with
  | nil =>
    simp only [run,List.length_nil,pow_zero,one_mul]
    apply weaken he
    nlinarith only [hE,hDD,mul_nonneg hc0 hDD]
  | cons d ds =>
    cases ds with
    | nil =>
      have hs := step_error d hx hxq hD he hc
      simp only [run,List.length_cons,List.length_nil,Nat.zero_add,pow_one]
      apply weaken hs
      have hi : q*(5*E+(10*c+3)*D)-(3*q*E+3*D*(c*q))=
          q*(2*E+(7*c+3)*D) := by ring
      apply sub_nonneg.mp
      rw [hi]
      positivity
    | cons e ds =>
      have hz : ds=[] := by simpa using Nat.eq_zero_of_le_zero (by simpa using hlen : ds.length≤0)
      subst ds
      have hs := PronicSuffixSharp.two_suffix_error d e hx hxq hD he hc
        (hd d (by simp))
      have hi : 5*q^2*E+(10*q*(c*q)+3*q^2)*D=q^2*(5*E+(10*c+3)*D) := by ring
      rw [hi] at hs
      exact hs

theorem three_suffix_error {x q D E : ℝ} {s t : ℝ×ℝ} (ds : List ℤ)
    (hq : 1≤q) (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : TraceError E s t) (hc : TraceBound q t)
    (hlen : ds.length≤3) (hd : ∀d∈ds,|(d:ℝ)|≤q^2) :
    TraceError (q^ds.length*(15*E+90*D)) (run x s ds) (run q t ds) := by
  have hE : 0≤E := (abs_nonneg _).trans he.1
  have hDD : 0≤D := (abs_nonneg _).trans hD
  have hq0 : 0≤q := by linarith
  by_cases h2 : ds.length≤2
  · have hh := short_suffix_error ds hq0 hx hxq hD (by norm_num : (0:ℝ)≤1) he
      (by simpa using hc) h2 hd
    apply weaken hh
    have hb : 5*E+(10*(1:ℝ)+3)*D≤15*E+90*D := by linarith
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 _)
  · cases ds with
    | nil => simp at h2
    | cons d ds =>
      cases ds with
      | nil => simp at h2
      | cons e ds =>
        cases ds with
        | nil => simp at h2
        | cons f ds =>
          have hz : ds=[] := by simpa using Nat.eq_zero_of_le_zero (by simpa using hlen : ds.length≤0)
          subst ds
          exact PronicSuffixBounds.three_suffix_error d e f hq hx hxq hD he hc
            (hd d (by simp)) (hd e (by simp))

end ArithmeticTopology.PronicShortSuffix
#print axioms ArithmeticTopology.PronicShortSuffix.short_suffix_error
#print axioms ArithmeticTopology.PronicShortSuffix.three_suffix_error
