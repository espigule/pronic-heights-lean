import ArithmeticTopology.BivariateBernstein

/-! Exact integer polynomial sign and strict Farkas certificates. The data are
untrusted; every sign, normal cancellation, and polynomial identity is checked
by the kernel. Strictness is retained for the currently failed halfplane. -/
namespace ArithmeticTopology.LinearHalfplaneCertificate
open BivariateInteger

def equal (p q : Uni) : Bool := (uadd p (uscale (-1) q)).all (fun z => decide (z=0))
def nonnegative (p : Uni) : Bool := p.all (fun z => decide (0≤z))

noncomputable section
private theorem ueval_zero (p : Uni) (h:p.all (fun z=>decide (z=0))=true) (x:ℝ) :
    ueval p x=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha:a=0:=of_decide_eq_true h.1
    simp [ueval,ha,ih h.2]

theorem equal_sound {p q : Uni} (h:equal p q=true) (x:ℝ) : ueval p x=ueval q x := by
  have hz:=ueval_zero (uadd p (uscale (-1) q)) h x
  rw [ueval_add,ueval_scale] at hz
  norm_num at hz
  linarith
end

/-- Unnormalized Bernstein basis on the integer-scaled interval `[L/D,U/D]`. -/
def bernstein (D L U:ℤ) (degree i:ℕ) : Uni → Uni
  | [] => []
  | a::p => uadd (uscale a (umul (upow [-L,D] i) (upow [U,-D] (degree-i))))
      (bernstein D L U degree (i+1) p)

def signCheck (p : Uni) (D L U M:ℤ) (degree:ℕ) (coeff:Uni) : Bool :=
  decide (0<M) && nonnegative coeff && equal (uscale (-M) p) (bernstein D L U degree 0 coeff)

noncomputable section
private theorem bernstein_nonneg (D L U:ℤ) (degree i:ℕ) (coeff:Uni)
    (hc:nonnegative coeff=true) (x:ℝ) (hl:(L:ℝ)≤D*x) (hu:(D:ℝ)*x≤U) :
    0≤ueval (bernstein D L U degree i coeff) x := by
  induction coeff generalizing i with
  | nil => simp [bernstein,ueval]
  | cons a p ih =>
    simp only [nonnegative,List.all_cons,Bool.and_eq_true] at hc
    have ha:0≤a:=of_decide_eq_true hc.1
    have har:(0:ℝ)≤a:=by exact_mod_cast ha
    rw [bernstein,ueval_add,ueval_scale,ueval_mul,ueval_pow,ueval_pow]
    have hlo:0≤ueval [-L,D] x:=by simp [ueval]; linarith
    have hup:0≤ueval [U,-D] x:=by simp [ueval]; linarith
    exact add_nonneg (mul_nonneg har (mul_nonneg (pow_nonneg hlo _) (pow_nonneg hup _)))
      (ih (i+1) hc.2)

/-- A finite integer identity proves the sign at every real point of the band. -/
theorem signCheck_sound {p:Uni} {D L U M:ℤ} {degree:ℕ} {coeff:Uni}
    (h:signCheck p D L U M degree coeff=true)
    (x:ℝ) (hl:(L:ℝ)≤D*x) (hu:(D:ℝ)*x≤U) : ueval p x≤0 := by
  simp only [signCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm:(0:ℝ)<M:=by exact_mod_cast h.1.1
  have he:=equal_sound h.2 x
  rw [ueval_scale] at he
  have hn:=bernstein_nonneg D L U degree 0 coeff h.1.2 x hl hu
  push_cast at he
  nlinarith
end

structure Halfplane where
  nx : ℤ
  ny : ℤ
  offset : Uni
  deriving DecidableEq

def negate (c:Halfplane) : Halfplane := ⟨-c.nx,-c.ny,uscale (-1) c.offset⟩
def weightedOffset (a b c:Halfplane) (A B C:ℤ) : Uni :=
  uadd (uadd (uscale A a.offset) (uscale B b.offset)) (uscale C c.offset)
def farkasCheck (a b c:Halfplane) (A B C:ℤ) (p:Uni) : Bool :=
  decide (0<A ∧ 0≤B ∧ 0≤C ∧ A*a.nx+B*b.nx+C*c.nx=0 ∧ A*a.ny+B*b.ny+C*c.ny=0) &&
    equal (weightedOffset a b c A B C) p

noncomputable section
def Holds (c:Halfplane) (x P V:ℝ) : Prop := (c.nx:ℝ)*P+(c.ny:ℝ)*V≤ueval c.offset x
def Strict (c:Halfplane) (x P V:ℝ) : Prop := (c.nx:ℝ)*P+(c.ny:ℝ)*V<ueval c.offset x

theorem strict_implies_holds {c:Halfplane} {x P V:ℝ} (h:Strict c x P V) : Holds c x P V := h.le

theorem not_holds {c:Halfplane} {x P V:ℝ} (h:¬Holds c x P V) : Strict (negate c) x P V := by
  simp only [Holds,not_le] at h
  simp only [Strict,negate,ueval_scale,Int.cast_neg,Int.cast_negSucc,Int.cast_ofNat,Int.cast_one]
  linarith

/-- One strict failed test and two inherited weak inequalities contradict a
nonpositive weighted offset when their normals cancel with legal weights. -/
theorem strict_farkas {a b c:Halfplane} {A B C:ℤ} {p:Uni}
    (h:farkasCheck a b c A B C p=true) {x P V:ℝ}
    (hp:ueval p x≤0) (ha:Strict a x P V) (hb:Holds b x P V) (hc:Holds c x P V) : False := by
  simp only [farkasCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hA,hB,hC,hnx,hny⟩,he⟩:=h
  have hAr:(0:ℝ)<A:=by exact_mod_cast hA
  have hBr:(0:ℝ)≤B:=by exact_mod_cast hB
  have hCr:(0:ℝ)≤C:=by exact_mod_cast hC
  have hx:(A:ℝ)*a.nx+(B:ℝ)*b.nx+(C:ℝ)*c.nx=0:=by exact_mod_cast hnx
  have hy:(A:ℝ)*a.ny+(B:ℝ)*b.ny+(C:ℝ)*c.ny=0:=by exact_mod_cast hny
  have hpa:=mul_lt_mul_of_pos_left ha hAr
  have hpb:=mul_le_mul_of_nonneg_left hb hBr
  have hpc:=mul_le_mul_of_nonneg_left hc hCr
  have hsum:=add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hpa hpb) hpc
  have hoff:=equal_sound he x
  simp only [weightedOffset,ueval_add,ueval_scale] at hoff
  have hnormal:(A:ℝ)*((a.nx:ℝ)*P+(a.ny:ℝ)*V)+
      (B:ℝ)*((b.nx:ℝ)*P+(b.ny:ℝ)*V)+(C:ℝ)*((c.nx:ℝ)*P+(c.ny:ℝ)*V)=0 := by
    calc
      _=((A:ℝ)*a.nx+B*b.nx+C*c.nx)*P+((A:ℝ)*a.ny+B*b.ny+C*c.ny)*V:=by ring
      _=0:=by rw [hx,hy];ring
  change (A:ℝ)*((a.nx:ℝ)*P+(a.ny:ℝ)*V)+
    (B:ℝ)*((b.nx:ℝ)*P+(b.ny:ℝ)*V)+(C:ℝ)*((c.nx:ℝ)*P+(c.ny:ℝ)*V)<_ at hsum
  rw [hnormal,hoff] at hsum
  exact (not_lt_of_ge hp) hsum

end
end ArithmeticTopology.LinearHalfplaneCertificate
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.equal_sound
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.signCheck_sound
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.strict_implies_holds
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.not_holds
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.strict_farkas
