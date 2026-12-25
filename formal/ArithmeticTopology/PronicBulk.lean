import ArithmeticTopology.ParameterPersistence
import ArithmeticTopology.WholePlaneGeometry
import Mathlib.Data.Real.Sqrt

/-! Actual two-digit capture through the bulk of every pronic height.
The trace estimates use a completing-square identity and one rounding step. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicBulk

def height (q : ℕ) : ℕ := q*(q-1)
def target (q x : ℝ) : ℝ := 3*x^2-(4*q-2)*x+q*(q-1)
def gap (q x : ℝ) : ℝ := x*(2*x-(2*q-1))

/-- Uniform bulk estimates, with no square-root or derivative calculation. -/
theorem bulk_estimates {q x : ℝ} (hq : 3≤q) (hx : 0<x)
    (hl : q*(q-1)+1≤x^2) (hu : q*x≤q^2-1) :
    1/2≤target q x ∧ target q x≤q-2 ∧
    0<gap q x ∧ gap q x≤q-2 ∧ x^2+2*x<2*q*(q-1)+1 ∧ x<q := by
  have hqx : x<q := by nlinarith
  have hd : 0<q-x := sub_pos.mpr hqx
  have hhalf : q-x<1/2 := by
    nlinarith [sq_nonneg (x-(q-1/2))]
  have hprod : 1≤q*(q-x) := by nlinarith
  have hsmall : (q-x)^2≤(q-x)/2 := by nlinarith
  have htL : 1/2≤target q x := by
    unfold target
    nlinarith [sq_nonneg (x-q+1/2)]
  have htU : target q x≤q-2 := by unfold target; nlinarith
  have hgL : 0<gap q x := by
    unfold gap
    have hb : 0<2*x-(2*q-1) := by linarith
    exact mul_pos hx hb
  have hgU : gap q x≤q-2 := by unfold gap; nlinarith
  have hroom : x^2+2*x<2*q*(q-1)+1 := by
    have hp : 0≤(q-1)*(q-3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact ⟨htL,htU,hgL,hgU,hroom,hqx⟩

private theorem cast_height (q : ℕ) (hq : 1≤q) :
    (height q : ℝ)=(q:ℝ)*((q:ℝ)-1) := by
  simp [height,Nat.cast_sub hq]

/-- Nearest rounding selects an actual digit index in the stated finite range. -/
theorem bulk_round {q : ℕ} (hq : 3≤q) {x : ℝ} (hx : 0<x)
    (hl : (height q:ℝ)+1≤x^2) (hu : (q:ℝ)*x≤(q:ℝ)^2-1) :
    ∃ r : ℤ, 0≤r ∧ r≤(q:ℤ)-1 ∧ |target q x-(r:ℝ)|≤1/2 := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨htL,htU,_⟩ := bulk_estimates hqR hx (by simpa [cast_height q (by omega)] using hl) hu
  have hr := abs_sub_round (target q x)
  have hb := abs_le.mp hr
  refine ⟨round (target q x),?_,?_,hr⟩
  · have he : (0:ℝ)≤(round (target q x):ℝ) := by linarith
    exact_mod_cast he
  · have he : (round (target q x):ℝ)≤(q:ℝ)-1 := by linarith
    exact_mod_cast he

def bulkWord (q : ℕ) (hq : 3≤q) (r : ℤ) (hr0 : 0≤r) (hr1 : r≤(q:ℤ)-1) :
    List {d : ℤ // |d|≤(height q:ℤ)} :=
  [⟨2*(q:ℤ)-1,by
    have hqZ : (3:ℤ)≤q := by exact_mod_cast hq
    have he : (height q:ℤ)=(q:ℤ)*((q:ℤ)-1) := by simp [height,Nat.cast_sub (by omega : 1≤q)]
    rw [he]; apply abs_le.mpr; constructor <;> nlinarith⟩,
   ⟨-(height q:ℤ)+r,by
    have hqZ : (3:ℤ)≤q := by exact_mod_cast hq
    have he : (height q:ℤ)=(q:ℤ)*((q:ℤ)-1) := by simp [height,Nat.cast_sub (by omega : 1≤q)]
    rw [he]; apply abs_le.mpr; constructor <;> nlinarith⟩]

/-- The explicit admissible two-digit word enters the actual trace rectangle. -/
theorem bulk_word_entry {q : ℕ} (hq : 3≤q) {x : ℝ} (hx : 0<x)
    (hl : (height q:ℝ)+1≤x^2) (hu : (q:ℝ)*x≤(q:ℝ)^2-1) :
    ∃ ds : List {d : ℤ // |d|≤(height q:ℤ)},
      |(InvariantOrbits.run (fun d : {d : ℤ // |d|≤(height q:ℤ)} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).2| < StripInvariance.tau (height q) x x ∧
      |(InvariantOrbits.run (fun d : {d : ℤ // |d|≤(height q:ℤ)} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).1+
       (InvariantOrbits.run (fun d : {d : ℤ // |d|≤(height q:ℤ)} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).2| < StripInvariance.sigma (height q) x := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have he := cast_height q (by omega)
  obtain ⟨_,_,hg0,hgU,hroom,hxq⟩ := bulk_estimates hqR hx (by rwa [he] at hl) hu
  obtain ⟨r,hr0,hr1,hr⟩ := bulk_round hq hx hl hu
  refine ⟨bulkWord q hq r hr0 hr1,?_,?_⟩
  · have ht : (1/2:ℝ)<StripInvariance.tau (height q) x x :=
      StripInvariance.half_lt_tau hx (by simpa [he,mul_assoc] using hroom)
    convert hr.trans_lt ht using 1
    simp only [bulkWord,InvariantOrbits.run,InvariantOrbits.realStep]
    push_cast
    rw [he]
    unfold target
    congr 1
    ring
  · have hs : (q:ℝ)-1<StripInvariance.sigma (height q) x := by
      unfold StripInvariance.sigma
      rw [lt_div_iff₀ (by positivity : 0<2*x),he]
      have hp : 0≤((q:ℝ)-x)*((q:ℝ)-1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hb : |2*(target q x-(r:ℝ))-gap q x|≤(q:ℝ)-1 := by
      calc
        _ ≤ |2*(target q x-(r:ℝ))|+|gap q x| := abs_sub _ _
        _ = 2*|target q x-(r:ℝ)|+gap q x := by rw [abs_mul,abs_of_pos hg0]; norm_num
        _ ≤ (q:ℝ)-1 := by linarith
    convert hb.trans_lt hs using 1
    simp only [bulkWord,InvariantOrbits.run,InvariantOrbits.realStep]
    push_cast
    rw [he]
    unfold target gap
    congr 1
    ring

/-- The complete closed bulk interval lies in the genuine planar core interior. -/
theorem bulk_mem_interior_core {q : ℕ} (hq : 3≤q) {x : ℝ}
    (hl : Real.sqrt ((height q:ℝ)+1)≤x) (hu : x≤(q:ℝ)-1/(q:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (height q:ℤ)) := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have he := cast_height q (by omega)
  have hA : 0≤(height q:ℝ)+1 := by positivity
  have hs := Real.sq_sqrt hA
  have hs0 := Real.sqrt_nonneg ((height q:ℝ)+1)
  have hh6 : (6:ℝ)≤height q := by rw [he]; nlinarith
  have hx : 1<x := by nlinarith
  have hxl : (height q:ℝ)+1≤x^2 := by nlinarith
  have hxu : (q:ℝ)*x≤(q:ℝ)^2-1 := by
    have hp := mul_le_mul_of_nonneg_left hu (show 0≤(q:ℝ) by positivity)
    have hq0 : (q:ℝ)≠0 := by linarith
    field_simp at hp
    nlinarith
  obtain ⟨ds,hV,hS⟩ := bulk_word_entry hq (by linarith) hxl hxu
  apply ParameterPersistence.real_jet_trace_entry_interior_core hx (height q)
    (by
      have hhNat : 6≤height q := by exact_mod_cast hh6
      omega) _ ds hV.le hS.le
  simpa [he,mul_assoc] using (bulk_estimates hqR (by linarith) (by rwa [he] at hxl) hxu).2.2.2.2.1

end ArithmeticTopology.PronicBulk
#print axioms ArithmeticTopology.PronicBulk.bulk_estimates
#print axioms ArithmeticTopology.PronicBulk.bulk_round
#print axioms ArithmeticTopology.PronicBulk.bulk_word_entry
#print axioms ArithmeticTopology.PronicBulk.bulk_mem_interior_core
