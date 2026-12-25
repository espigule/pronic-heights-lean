import ArithmeticTopology.HeightTwoFixedBounds
import ArithmeticTopology.HeightTwoPhaseErrors

/-! Uniform actual real-prefix bounds for the long Tribonacci entry words. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoPrefixBounds
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseFunctions
set_option maxHeartbeats 1600000

def size (s : ℝ×ℝ) : ℝ := |s.1|+|s.2|

private theorem step_bound {x : ℝ} (hx0 : 0≤x) (hx2 : x≤2)
    (s : ℝ×ℝ) {d : ℤ} (hd : |d|≤2) : size (step x s d)+2≤4*(size s+2) := by
  have hdR : |(d:ℝ)|≤2 := by exact_mod_cast hd
  have hp : |x*s.1-(d:ℝ)|≤2*|s.1|+2 := by
    calc
      _ ≤ |x*s.1|+|(d:ℝ)| := abs_sub _ _
      _ = x*|s.1|+|(d:ℝ)| := by rw [abs_mul,abs_of_nonneg hx0]
      _ ≤ _ := by nlinarith [abs_nonneg s.1]
  have hv : |x*s.2+(x*s.1-(d:ℝ))|≤2*|s.2|+(2*|s.1|+2) := by
    calc
      _ ≤ |x*s.2|+|x*s.1-(d:ℝ)| := abs_add _ _
      _ = x*|s.2|+|x*s.1-(d:ℝ)| := by rw [abs_mul,abs_of_nonneg hx0]
      _ ≤ _ := by nlinarith [abs_nonneg s.2]
  dsimp [size,step]
  rw [add_sub_assoc]
  nlinarith [abs_nonneg s.2]

/-- A short legal suffix has a fixed elementary amplification bound. -/
theorem short_run {x : ℝ} (hx0 : 0≤x) (hx2 : x≤2)
    (ds : List ℤ) (hadm : ∀d∈ds,|d|≤2) (s : ℝ×ℝ) :
    size (run x s ds)+2≤4^ds.length*(size s+2) := by
  induction ds generalizing s with
  | nil => simp [run]
  | cons d ds ih =>
    have hp := step_bound hx0 hx2 s (hadm d (by simp))
    have hh := ih (fun a ha => hadm a (by simp [ha])) (step x s d)
    simp only [run,List.length_cons,pow_succ]
    calc
      _ ≤ 4^ds.length*(size (step x s d)+2) := hh
      _ ≤ 4^ds.length*(4*(size s+2)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring

private theorem order_power {r : ℝ} (hr : 9/5≤r) (m : ℕ) : (m:ℝ)≤r^(3*m) := by
  have hr1 : 1≤r := by linarith
  have h3 : 2≤r^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/5) hr 3]
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : 1≤r^(3*m) := one_le_pow₀ hr1
    have he : r^(3*(m+1))=r^(3*m)*r^3 := by rw [Nat.mul_add,pow_add]
    rw [he]
    push_cast
    nlinarith

private theorem fixed_bounds {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |fixedP x|≤2 ∧ |fixedV x|≤3 := by
  have hb := HeightTwoPhaseBounds.box_bounds hx0 hxr hr1
  have hn := HeightTwoFixedBounds.polynomial_bounds hx0 hxr hr1
  have hd : 0<denom x := by linarith [hb.denom_lower]
  constructor
  · rw [fixedP,abs_div,abs_neg,abs_of_nonneg (by dsimp [HeightTwoFixedBounds.numP] at hn; linarith [hn.2.2.1]),abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have hp := hn.2.2.2.1
    dsimp [HeightTwoFixedBounds.numP] at hp
    linarith [hb.denom_lower]
  · rw [fixedV,abs_div,abs_of_nonneg (by dsimp [HeightTwoFixedBounds.numV] at hn; linarith [hn.2.2.2.2.1]),abs_of_nonneg (sq_nonneg _)]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    have hp := hn.2.2.2.2.2.1
    dsimp [HeightTwoFixedBounds.numV] at hp
    nlinarith [hb.denom_lower]

private theorem omega_bound {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) : |omega x|≤81*(r-x) := by
  have hb := HeightTwoPhaseBounds.box_bounds hx0 hxr hr1
  have hd : denom x≠0 := ne_of_gt (by linarith [hb.denom_lower])
  have hδ : 0≤r-x := sub_nonneg.mpr hxr
  have hδ1 : r-x≤1 := by linarith
  have he := HeightTwoPhaseBounds.eta_abs_lt hx0 hxr hr1
  have hs := HeightTwoPhaseErrors.eta_slope_combination hx0 hxr hr1
  rw [omega_identity hr hd]
  rw [show -2*x*(r-x)*eta r x+(r-x)^2*(eta r x+x*etaSlope r x) = (r-x)^2*(eta r x+x*etaSlope r x)-2*x*(r-x)*eta r x by ring]
  calc
    _ ≤ |(r-x)^2*(eta r x+x*etaSlope r x)|+|2*x*(r-x)*eta r x| := abs_sub _ _
    _ = (r-x)^2*|eta r x+x*etaSlope r x|+2*x*(r-x)*|eta r x| := by
      simp only [abs_mul,abs_pow,abs_of_nonneg hδ,abs_of_nonneg hb.x_nonneg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ (r-x)^2*53+2*x*(r-x)*7 := add_le_add
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
      (mul_le_mul_of_nonneg_left he.le (by positivity))
    _ ≤ 81*(r-x) := by
      have hxx : 2*x*(r-x)≤4*(r-x) := by nlinarith [hb.x_le]
      nlinarith [mul_nonneg hδ (show 0≤1-(r-x) by linarith)]

/-- Every complete periodic-block prefix has bounded true P,V coordinates. -/
theorem block_endpoint {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ)
    (hphase : (r-x)*r^(3*m)≤1) : size (run x (1,1) (entryWord m))≤126 := by
  have hx : 0≤x := by linarith
  have hr0 : 0≤r := by linarith
  have hδ : 0≤r-x := sub_nonneg.mpr hxr
  have hδ1 : r-x≤1 := by linarith
  have hp := pow_le_pow_left₀ hx hxr (3*m)
  have hpδ : x^(3*m)*(r-x)≤1 := by nlinarith [mul_le_mul_of_nonneg_right hp hδ]
  have hmδ : (m:ℝ)*(r-x)≤1 := by
    have hh := mul_le_mul_of_nonneg_right (order_power (le_trans hx0 hxr) m) hδ
    nlinarith
  have hb := fixed_bounds hx0 hxr hr1
  have hpi := HeightTwoPhaseErrors.pi_abs_le hr hx0 hxr hr1
  have homega := omega_bound hr hx0 hxr hr1
  have hden : denom x≠0 := ne_of_gt (denom_pos (by linarith))
  have hppi : x^(3*m)*|pi x|≤10 := by
    have hh := mul_le_mul_of_nonneg_left hpi (pow_nonneg hx (3*m))
    have ht : x^(3*m)*(r-x)^2≤1 := by
      have hh := mul_le_mul_of_nonneg_right hpδ hδ
      nlinarith
    nlinarith
  have hpomega : x^(3*m)*|omega x|≤81 := by
    have hh := mul_le_mul_of_nonneg_left homega (pow_nonneg hx (3*m))
    nlinarith
  have hmpi : x^(3*m)*(3*(m:ℝ)*|pi x|)≤30 := by
    have hh := mul_le_mul_of_nonneg_left hpi (by positivity : 0≤x^(3*m)*(m:ℝ))
    have ht := mul_le_mul hpδ hmδ (by positivity : 0≤(m:ℝ)*(r-x)) (by norm_num : (0:ℝ)≤1)
    nlinarith
  rw [centered_prefix hden]
  dsimp [size]
  have hP := abs_add (fixedP x) (x^(3*m)*pi x)
  have hV := abs_add (fixedV x) (x^(3*m)*(omega x+3*(m:ℝ)*pi x))
  have hO := abs_add (omega x) (3*(m:ℝ)*pi x)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hx (3*m))] at hP hV
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤3*(m:ℝ))] at hO
  have hh := mul_le_mul_of_nonneg_left hO (pow_nonneg hx (3*m))
  nlinarith

private theorem short_bound {x : ℝ} (hx0 : 0≤x) (hx2 : x≤2)
    (ds : List ℤ) (hadm : ∀d∈ds,|d|≤2) (hlen : ds.length≤6)
    (s : ℝ×ℝ) (hs : size s≤126) : size (run x s ds)≤524288 := by
  have hh := short_run hx0 hx2 ds hadm s
  have hp : (4:ℝ)^ds.length≤4^6 := pow_le_pow_right₀ (by norm_num) hlen
  have hb := mul_le_mul hp (show size s+2≤128 by linarith)
    (by dsimp [size]; positivity : 0≤size s+2) (by norm_num : (0:ℝ)≤4^6)
  norm_num at hb
  linarith

/-- Uniform control includes every partial periodic block, not only its endpoint. -/
theorem entry_prefix {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ)
    (hphase : (r-x)*r^(3*m)≤1) (n : ℕ) :
    size (run x (1,1) ((entryWord m).take n))≤524288 := by
  have hx : 0≤x := by linarith
  have hx2 : x≤2 := by linarith
  have hrR : 1≤r := by linarith
  induction m with
  | zero =>
    apply short_bound hx hx2 _ ?_ ?_ (1,1) (by norm_num [size])
    · intro d hd
      exact prefix_admissible 0 d (List.mem_of_mem_take hd)
    · simp only [entryWord,blocks,List.append_nil,List.length_take,List.length_cons,List.length_nil]
      omega
  | succ m ih =>
    have he : entryWord (m+1)=entryWord m++[-1,-1,-2] := by simp [entryWord,blocks,List.append_assoc]
    have hphase' : (r-x)*r^(3*m)≤1 := by
      have hp := pow_le_pow_right₀ hrR (show 3*m≤3*(m+1) by omega)
      exact (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hxr)).trans hphase
    rw [he]
    by_cases hn : n≤(entryWord m).length
    · rw [List.take_append_of_le_length hn]
      exact ih hphase'
    · rw [List.take_append_eq_append_take,List.take_of_length_le (by omega : (entryWord m).length≤n),run_append]
      apply short_bound hx hx2 _ ?_ ?_ _ (block_endpoint hr hx0 hxr hr1 m hphase')
      · intro d hd
        have hh := List.mem_of_mem_take hd
        norm_num at hh
        rcases hh with rfl|rfl <;> norm_num
      · simp only [List.length_take,List.length_cons,List.length_nil]
        omega

/-- A legal suffix of length at most six preserves one uniform bound on all
actual real prefixes of the complete entry word. -/
theorem full_prefix {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ)
    (hphase : (r-x)*r^(3*m)≤1) (ds : List ℤ)
    (hadm : ∀d∈ds,|d|≤2) (hlen : ds.length≤6) (n : ℕ) :
    size (run x (1,1) ((entryWord m++ds).take n))≤524288 := by
  by_cases hn : n≤(entryWord m).length
  · rw [List.take_append_of_le_length hn]
    exact entry_prefix hr hx0 hxr hr1 m hphase n
  · rw [List.take_append_eq_append_take,List.take_of_length_le (by omega : (entryWord m).length≤n),run_append]
    apply short_bound (by linarith) (by linarith) _
      (fun d hd => hadm d (List.mem_of_mem_take hd)) ?_ _ (block_endpoint hr hx0 hxr hr1 m hphase)
    exact (List.length_take_le' _ _).trans hlen

/-- Split-word interface for the quantitative complex perturbation argument. -/
theorem split_prefix {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ)
    (hphase : (r-x)*r^(3*m)≤1) (ds : List ℤ)
    (hadm : ∀d∈ds,|d|≤2) (hlen : ds.length≤6)
    (pre post : List ℤ) (hsplit : entryWord m++ds=pre++post) :
    |(run x (1,1) pre).1|≤100000000 ∧ |(run x (1,1) pre).2|≤100000000 := by
  have hh := full_prefix hr hx0 hxr hr1 m hphase ds hadm hlen pre.length
  rw [hsplit,List.take_append_of_le_length (le_refl _),List.take_length] at hh
  change |(run x (1,1) pre).1|+|(run x (1,1) pre).2|≤524288 at hh
  constructor <;> nlinarith [abs_nonneg (run x (1,1) pre).1,abs_nonneg (run x (1,1) pre).2]

end ArithmeticTopology.HeightTwoPrefixBounds
#print axioms ArithmeticTopology.HeightTwoPrefixBounds.short_run
#print axioms ArithmeticTopology.HeightTwoPrefixBounds.block_endpoint

#print axioms ArithmeticTopology.HeightTwoPrefixBounds.entry_prefix
#print axioms ArithmeticTopology.HeightTwoPrefixBounds.full_prefix
#print axioms ArithmeticTopology.HeightTwoPrefixBounds.split_prefix
