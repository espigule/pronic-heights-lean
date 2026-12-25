import ArithmeticTopology.DoubleZeroOrbit
import ArithmeticTopology.UniversalDoubleZeroBound
import Mathlib.Algebra.Group.Int.Even

/-! Saturation of the universal double-zero bound forces the complete address. -/
noncomputable section
namespace ArithmeticTopology.SquareEndpointRigidity

/-- Equality in the universal orbit bounds forces the first digit and the
constant saturated tail, without any compactness or limit argument. -/
theorem extremal_orbit_digits {H:ℕ} {r:ℝ} (_hr:0<r) (hH:r^2=(H:ℝ))
    (s:ℕ→ℝ×ℝ) (d:ℕ→ℤ) (hs:s 0=(1,1))
    (hb:∀n,|(s n).1|≤r ∧ |(s n).2|≤1)
    (hd:∀n,-(H:ℤ)≤d n)
    (ht:∀n,s (n+1)=CentralWords.step (r+1) (s n) (d n)) :
    (d 0:ℝ)=1+2*r ∧ ∀n,d (n+1)=-(H:ℤ) := by
  have hp1 : (s 1).1=r+1-d 0 := by rw [show 1=0+1 by rfl,ht,hs]; simp [CentralWords.step]
  have hv1 : (s 1).2=r+1+(s 1).1 := by rw [show 1=0+1 by rfl,ht,hs]; dsimp [CentralWords.step]; ring
  have hP : (s 1).1= -r := by
    have hpl := (abs_le.mp (hb 1).1).1
    have hvu := (abs_le.mp (hb 1).2).2
    linarith
  have first : (d 0:ℝ)=1+2*r := by linarith
  have step_sat (n:ℕ) (hn:(s n).1= -r) :
      d n= -(H:ℤ) ∧ (s (n+1)).1= -r := by
    have he : (s (n+1)).1=(r+1)*(s n).1-d n := by rw [ht]; rfl
    rw [hn] at he
    have hpl := (abs_le.mp (hb (n+1)).1).1
    have hdl : -(H:ℝ)≤d n := by exact_mod_cast hd n
    have hde : (d n:ℝ)= -(H:ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hde,by nlinarith⟩
  have allP : ∀n,(s (n+1)).1= -r := by
    intro n
    induction n with
    | zero => exact hP
    | succ n ih => exact (step_sat (n+1) ih).2
  exact ⟨first,fun n=>(step_sat (n+1) (allP n)).1⟩

/-- The universal endpoint of a genuine integer double zero forces a square
height, an integerq≥3, and the unique extremal digit sequence. -/
theorem universal_equality_digits {H:ℕ} (hH:1≤H) {d:ℕ→ℤ}
    (hd:∀n,|d n|≤(H:ℤ))
    (hv:HasSum (fun n:ℕ=>(d n:ℝ)*((1+Real.sqrt (H:ℝ))⁻¹)^(n+1)) 1)
    (hw:HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*((1+Real.sqrt (H:ℝ))⁻¹)^(n+1)) 0) :
    ∃q:ℕ,3≤q ∧ H=q^2 ∧ d 0=2*(q:ℤ)+1 ∧ ∀n,d (n+1)= -((q:ℤ)^2) := by
  let r:ℝ:=Real.sqrt (H:ℝ)
  have hHpos:(0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hr:0<r := Real.sqrt_pos.mpr hHpos
  have hsq:r^2=(H:ℝ) := Real.sq_sqrt hHpos.le
  have hx:1<1+r := by linarith
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit hx hd hv hw
  have hp:(H:ℝ)/(1+r-1)=r := by rw [←hsq]; field_simp; ring
  have hV:(H:ℝ)/(1+r-1)^2=1 := by rw [←hsq]; field_simp
  have he := extremal_orbit_digits hr hsq s d hs
    (fun n=>by simpa only [hp,hV] using hb n)
    (fun n=>(abs_le.mp (hd n)).1) (by simpa only [add_comm r 1] using ht)
  let m:ℤ:=d 0-1
  have hm:(m:ℝ)=2*r := by dsimp [m]; push_cast; linarith [he.1]
  have hm2:m^2=4*(H:ℤ) := by
    have hreal:(m:ℝ)^2=4*(H:ℝ) := by rw [hm]; nlinarith
    exact_mod_cast hreal
  have hmEven:Even m := (Int.even_pow.mp (show Even (m^2) from by
    rw [hm2]; exact ⟨2*(H:ℤ),by ring⟩)).1
  obtain ⟨q,hq⟩ := hmEven
  have hqr:(q:ℝ)=r := by
    have hi:(m:ℝ)=(q:ℝ)+(q:ℝ) := by exact_mod_cast hq
    linarith
  have hq0:0≤q := by exact_mod_cast (show (0:ℝ)≤q by rw [hqr]; exact hr.le)
  have hqH:(H:ℤ)=q^2 := by
    have hi:(H:ℝ)=(q:ℝ)^2 := by rw [hqr,hsq]
    exact_mod_cast hi
  have hfirst:d 0=2*q+1 := by
    have hi:(d 0:ℝ)=2*(q:ℝ)+1 := by rw [hqr]; linarith [he.1]
    exact_mod_cast hi
  have hq3:3≤q := by
    have hb0 := (abs_le.mp (hd 0)).2
    rw [hfirst,hqH] at hb0
    by_contra hn
    have hq2:q≤2 := by omega
    interval_cases q <;> norm_num at hb0
  have hcast:(q.toNat:ℤ)=q := Int.toNat_of_nonneg hq0
  refine ⟨q.toNat,by omega,?_,?_,?_⟩
  · exact_mod_cast (show (H:ℤ)=(q.toNat:ℤ)^2 by rw [hcast]; exact hqH)
  · simpa only [hcast] using hfirst
  · intro n
    simpa only [hcast,hqH] using he.2 n

/-- At a square height the extremal address is unique. -/
theorem square_endpoint_digits {q:ℕ} (hq:3≤q) {d:ℕ→ℤ}
    (hd:∀n,|d n|≤(q:ℤ)^2)
    (hv:HasSum (fun n:ℕ=>(d n:ℝ)*((q:ℝ)+1)⁻¹^(n+1)) 1)
    (hw:HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*((q:ℝ)+1)⁻¹^(n+1)) 0) :
    d 0=2*(q:ℤ)+1 ∧ ∀n,d (n+1)= -((q:ℤ)^2) := by
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have hx:1<(q:ℝ)+1 := by linarith
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit (h:=q^2) hx
    (by simpa only [Nat.cast_pow] using hd) hv hw
  have hp:((q^2:ℕ):ℝ)/((q:ℝ)+1-1)=(q:ℝ) := by push_cast; field_simp; ring
  have hV:((q^2:ℕ):ℝ)/((q:ℝ)+1-1)^2=1 := by push_cast; field_simp
  have he := extremal_orbit_digits (show (0:ℝ)<q by linarith)
    (show (q:ℝ)^2=((q^2:ℕ):ℝ) by norm_cast) s d hs
    (fun n=>by simpa only [hp,hV] using hb n)
    (fun n=>by simpa only [Nat.cast_pow] using (abs_le.mp (hd n)).1) ht
  exact ⟨by exact_mod_cast (by linarith [he.1] : (d 0:ℝ)=2*(q:ℝ)+1),
    by simpa only [Nat.cast_pow] using he.2⟩

end ArithmeticTopology.SquareEndpointRigidity
#print axioms ArithmeticTopology.SquareEndpointRigidity.extremal_orbit_digits
#print axioms ArithmeticTopology.SquareEndpointRigidity.universal_equality_digits
#print axioms ArithmeticTopology.SquareEndpointRigidity.square_endpoint_digits
