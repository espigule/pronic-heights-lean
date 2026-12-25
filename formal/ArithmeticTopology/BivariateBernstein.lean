import ArithmeticTopology.BivariateInteger

/-! Kernel-computable coefficient equality and a positive Bernstein certificate. -/
namespace ArithmeticTopology.BivariateBernstein
open BivariateInteger

def zeroCheck (p:Poly) : Bool := p.all (fun r=>r.all (fun z=>decide (z=0)))
def equal (p q:Poly) : Bool := zeroCheck (add p (scale (-1) q))
def nonnegative (p:Poly) : Bool := p.all (fun r=>r.all (fun z=>decide (0≤z)))
def row (degree i:ℕ) : Uni → Uni
  | [] => []
  | a::p => uadd (uscale a (umul (upow [0,1] i) (upow [1,-1] (degree-i))))
      (row degree (i+1) p)
def certificate (degree:ℕ) (p:Poly) : Poly := add [[1]] (p.map (row degree 0))

noncomputable section
private theorem ueval_zero (p:Uni) (h:p.all (fun z=>decide (z=0))=true) (t:ℝ) :
    ueval p t=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha : a=0 := of_decide_eq_true h.1
    have hp := h.2
    simp [ueval,ha,ih hp]

private theorem eval_zero (p:Poly) (h:zeroCheck p=true) (k t:ℝ) : eval p k t=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [zeroCheck,nonnegative,List.all_cons,Bool.and_eq_true] at h
    have ha := h.1
    have hp := h.2
    simp only [eval,ueval_zero a ha t,ih hp,mul_zero,add_zero]

theorem equal_sound {p q:Poly} (h:equal p q=true) (k t:ℝ) : eval p k t=eval q k t := by
  have hh := eval_zero (add p (scale (-1) q)) h k t
  rw [eval_add,eval_scale] at hh
  norm_num at hh
  linarith

private theorem row_nonneg (degree i:ℕ) (p:Uni)
    (h:p.all (fun z=>decide (0≤z))=true) {t:ℝ} (ht0:0≤t) (ht1:t≤1) :
    0≤ueval (row degree i p) t := by
  induction p generalizing i with
  | nil => simp [row,ueval]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha : 0≤a := of_decide_eq_true h.1
    have har : (0:ℝ)≤a := by exact_mod_cast ha
    have hp := h.2
    rw [row,ueval_add,ueval_scale,ueval_mul,ueval_pow,ueval_pow]
    have hT : ueval [0,1] t=t := by simp [ueval]
    have hU : ueval [1,-1] t=1-t := by simp [ueval]; ring
    rw [hT,hU]
    exact add_nonneg (mul_nonneg har (mul_nonneg (pow_nonneg ht0 _)
      (pow_nonneg (by linarith) _))) (ih (i+1) hp)

private theorem rows_nonneg (degree:ℕ) (p:Poly) (h:nonnegative p=true)
    {k t:ℝ} (hk:0≤k) (ht0:0≤t) (ht1:t≤1) :
    0≤eval (p.map (row degree 0)) k t := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [zeroCheck,nonnegative,List.all_cons,Bool.and_eq_true] at h
    have ha := h.1
    have hp := h.2
    simp only [List.map_cons,eval]
    exact add_nonneg (row_nonneg degree 0 a ha ht0 ht1) (mul_nonneg hk (ih hp))

theorem certificate_pos (degree:ℕ) (p:Poly) (h:nonnegative p=true)
    {k t:ℝ} (hk:0≤k) (ht0:0≤t) (ht1:t≤1) :
    0<eval (certificate degree p) k t := by
  rw [certificate,eval_add]
  have hs := rows_nonneg degree p h hk ht0 ht1
  simpa [eval,ueval] using (show 0<1+eval (p.map (row degree 0)) k t by linarith)

end
end ArithmeticTopology.BivariateBernstein
