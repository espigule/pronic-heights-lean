import ArithmeticTopology.TerminalWedge
import ArithmeticTopology.InvariantOrbits

/-! Uniform control of every excursion and every short exit state. -/
noncomputable section
namespace ArithmeticTopology.TerminalBounds
open CentralWords TerminalRenewal TerminalWedge

def bounded (B : ℝ) (s : ℝ × ℝ) : Prop := |s.1| ≤ B ∧ |s.2| ≤ B

def wordRadius (B : ℝ) (n : ℕ) : ℝ := 6^n*B+(6/5)*(6^n-1)

/-- Monotonicity bounds the entire excursion by its stopping value. -/
theorem excursionC_mono {x u w : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (hw : 0 ≤ w)
    {k m : ℕ} (hkm : k ≤ m) : excursionC x u w k ≤ excursionC x u w m := by
  have hp := pow_le_pow_right₀ hx hkm
  have hk : (k:ℝ) ≤ m := by exact_mod_cast hkm
  dsimp [excursionC]
  apply mul_le_mul hp ?_ (by positivity) (by positivity)
  nlinarith

/-- A stopped positive excursion stays in one fixed rectangle, independent
of its length and of the terminal parameter. -/
theorem excursion_states_bounded {x u w : ℝ} {m : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : excursionC x u w m < 2)
    (k : ℕ) (hk : k ≤ m) :
    bounded 3 (run x (centerP x+u,radiusV x+w) (List.replicate k (-2))) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hrne := hr0.ne'
  have hck : excursionC x u w k < 2 := lt_of_le_of_lt
    (excursionC_mono (by linarith) hu hw hk) hc
  have ha0 : 0 ≤ excursionA x u k := by dsimp [excursionA]; positivity
  have hca : 2*excursionA x u k ≤ excursionC x u w k := by
    dsimp [excursionA,excursionC]
    have hnp : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hp : 0 ≤ x^k := by positivity
    nlinarith [mul_nonneg hp (show 0 ≤ w+(k:ℝ)*u by positivity)]
  have hP0 : -2 ≤ centerP x := by
    dsimp [centerP]
    rw [le_div_iff₀ hr0]
    linarith
  have hP1 : centerP x ≤ 0 := by dsimp [centerP]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le
  have hB0 : 0 ≤ radiusV x := by dsimp [radiusV]; positivity
  have hB1 : radiusV x ≤ 1 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  rw [excursion_formula hrne]
  unfold bounded
  simp only [abs_le]
  constructor <;> constructor <;> linarith

/-- Every least excursion selected for a small terminal wedge has uniformly
bounded intermediate states, with no bound required on its word length. -/
theorem bounded_first_crossing {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huH : u < coneLevel x) :
    ∃ m : ℕ, 1 ≤ m ∧ crossingLevel x ≤ excursionC x u w m ∧
      excursionA x u m ≤ (x-2)/x^2 ∧
      excursionC x u w m < 1/x+excursionA x u m ∧
      ∀ k ≤ m, bounded 3
        (run x (centerP x+u,radiusV x+w) (List.replicate k (-2))) := by
  obtain ⟨m,hm,_,hc,ha,hcm⟩ := terminal_first_crossing hl hr hu hw hwu huH
  have hx : 0 < x := by linarith
  have hq : (x-2)/x^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0<x^2)]
    nlinarith
  have hi : 1/x ≤ 1 := by rw [div_le_iff₀ hx]; linarith
  have hc2 : excursionC x u w m < 2 := by linarith
  exact ⟨m,hm,hc,ha,hcm,fun k hk => excursion_states_bounded hl hu.le hw hc2 k hk⟩

/-- One legal digit has an explicit uniform effect on both coordinates. -/
theorem step_bound {x B : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3) (hB : 0 ≤ B)
    (s : ℝ × ℝ) (hs : bounded B s) (d : ℤ) (hd : -6 ≤ d ∧ d ≤ 6) :
    bounded (6*B+6) (step x s d) := by
  have hdabs : |(d:ℝ)| ≤ 6 := by
    rw [abs_le]
    constructor
    · exact_mod_cast hd.1
    · exact_mod_cast hd.2
  have hp : |x*s.1| ≤ 3*B := by
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul hx3 hs.1 (abs_nonneg _) (by norm_num)
  have hv : |x*s.2| ≤ 3*B := by
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul hx3 hs.2 (abs_nonneg _) (by norm_num)
  constructor
  · change |x*s.1-(d:ℝ)| ≤ 6*B+6
    have hh := abs_sub (x*s.1) (d:ℝ)
    linarith
  · change |x*s.2+x*s.1-(d:ℝ)| ≤ 6*B+6
    have hh := abs_sub (x*s.2+x*s.1) (d:ℝ)
    have hh' := abs_add (x*s.2) (x*s.1)
    linarith

/-- The explicit radius bound controls an arbitrary admissible word. -/
theorem word_bound {x B : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3) (hB : 0 ≤ B)
    (s : ℝ × ℝ) (hs : bounded B s) (ds : List ℤ) (hd : Admissible ds) :
    bounded (wordRadius B ds.length) (run x s ds) := by
  induction ds generalizing B s with
  | nil => simpa [run,wordRadius] using hs
  | cons d ds ih =>
    have hh := step_bound hx hx3 hB s hs d (hd d (by simp))
    have ht : Admissible ds := fun e he => hd e (by simp [he])
    have hrec := ih (by positivity : 0≤6*B+6) (step x s d) hh ht
    have hid : wordRadius (6*B+6) ds.length = wordRadius B (d::ds).length := by
      simp only [wordRadius,List.length_cons,pow_succ]
      ring
    simpa only [run,hid] using hrec

/-- A legal word of length at most three started in the radius-three
rectangle ends in the explicit radius-906 rectangle. -/
theorem short_word_bound {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (s : ℝ × ℝ) (hs : bounded 3 s) (ds : List ℤ) (hd : Admissible ds)
    (hn : ds.length ≤ 3) : bounded 906 (run x s ds) := by
  have hb := word_bound hx hx3 (by norm_num : (0:ℝ)≤3) s hs ds hd
  have hcases : ds.length=0 ∨ ds.length=1 ∨ ds.length=2 ∨ ds.length=3 := by omega
  have hr : wordRadius 3 ds.length ≤ 906 := by
    rcases hcases with h|h|h|h <;> norm_num [wordRadius,h]
  exact ⟨hb.1.trans hr,hb.2.trans hr⟩

/-- Every prefix of a short legal word satisfies the same explicit bound. -/
theorem short_prefix_bound {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (s : ℝ × ℝ) (hs : bounded 3 s) (ds : List ℤ) (hd : Admissible ds)
    (hn : ds.length ≤ 3) (k : ℕ) : bounded 906 (run x s (ds.take k)) := by
  apply short_word_bound hx hx3 s hs (ds.take k)
  · exact fun d hd' => hd d (List.mem_of_mem_take hd')
  · exact (List.length_take_le' k ds).trans hn

/-- Both available members of every terminal wedge lie in the fixed
radius-three rectangle before any compact-cone word is applied. -/
theorem paired_states_bounded {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 ≤ u) (huW : u ≤ wedgeWidth x) (hw : 0 ≤ w) (hwu : w ≤ u) :
    bounded 3 (centerP x+u,radiusV x+w) ∧
      bounded 3 (centerP x+u-1,radiusV x+w-1) := by
  have hr0 : 0 < x-1 := by linarith
  have hP0 : -2 ≤ centerP x := by
    dsimp [centerP]
    rw [le_div_iff₀ hr0]
    linarith
  have hP1 : centerP x ≤ 0 := by dsimp [centerP]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le
  have hB0 : 0 ≤ radiusV x := by dsimp [radiusV]; positivity
  have hB1 : radiusV x ≤ 1 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  have hW := (terminal_bounds hl hr).2.2.2.2.2.2
  unfold bounded
  simp only [abs_le]
  constructor <;> constructor <;> constructor <;> linarith

/-- The entire moving return rectangle lies in the same fixed initial
bounding rectangle used by the finite-word estimates. -/
theorem rectangle_states_bounded {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x)
    (s : ℝ × ℝ) (hs : rectangle x s) : bounded 3 s := by
  have hr0 : 0 < x-1 := by linarith
  have hA : 3/(x-1) ≤ 3 := by rw [div_le_iff₀ hr0]; linarith
  have hB : radiusV x ≤ 3 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  exact ⟨hs.1.trans hA,hs.2.trans hB⟩

/-- The compact paired-cone source itself supplies bounded initial states;
no separate bounding hypothesis is required of its certificate. -/
theorem cone_states_bounded {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 1/28 ≤ u) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : u+w ≤ 1/3) :
    bounded 3 (centerP x+u,radiusV x+w) ∧
      bounded 3 (centerP x+u-1,radiusV x+w-1) := by
  have hr0 : 0 < x-1 := by linarith
  have hinv : 1/(x-1) ≤ 2/3 := by rw [div_le_iff₀ hr0]; linarith
  have hW : 1/3 ≤ wedgeWidth x := by dsimp [wedgeWidth]; linarith
  apply paired_states_bounded hl hr (by linarith) (by linarith) hw hwu

/-- Concatenating an arbitrarily long controlled excursion with a short
legal exit controls every intermediate state by the same radius906. -/
theorem excursion_exit_prefix_bound {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (s : ℝ × ℝ) (m : ℕ)
    (he : ∀ k ≤ m, bounded 3 (run x s (List.replicate k (-2))))
    (ds : List ℤ) (hd : Admissible ds) (hn : ds.length ≤ 3) (k : ℕ) :
    bounded 906 (run x s ((List.replicate m (-2) ++ ds).take k)) := by
  rw [List.take_append_eq_append_take]
  by_cases hk : k ≤ m
  · simp only [List.take_replicate,Nat.min_eq_left hk,List.length_replicate,
      Nat.sub_eq_zero_of_le hk,List.take_zero,List.append_nil]
    have hh := he k hk
    exact ⟨hh.1.trans (by norm_num),hh.2.trans (by norm_num)⟩
  · have hmk : m ≤ k := by omega
    simp only [List.take_replicate,Nat.min_eq_right hmk,List.length_replicate]
    rw [run_append]
    exact short_prefix_bound hx hx3 _ (he m le_rfl) ds hd hn (k-m)

/-- Every state in the bounded-return semantics is the endpoint of a
proper prefix of the actual word. -/
theorem intermediate_prefix {S D : Type*} (F : D → S → S)
    (ds : List D) (s : S) (t : S)
    (ht : t ∈ InvariantOrbits.intermediateStates F ds s) :
    ∃ k : ℕ, k < ds.length ∧ t = InvariantOrbits.run F (ds.take k) s := by
  induction ds generalizing s with
  | nil => simp [InvariantOrbits.intermediateStates] at ht
  | cons d ds ih =>
    change t ∈ s :: InvariantOrbits.intermediateStates F ds (F d s) at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨0,by simp,by rfl⟩
    · obtain ⟨k,hk,hkt⟩ := ih (F d s) ht
      refine ⟨k+1,by simpa using Nat.succ_lt_succ hk,?_⟩
      simpa only [List.take_succ_cons,InvariantOrbits.run] using hkt

private theorem central_run_eq (x : ℝ) (ds : List ℤ) (s : ℝ × ℝ) :
    InvariantOrbits.run (fun d s => step x s d) ds s = run x s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (step x s d)

/-- Prefix bounds and a verified final rectangle state are precisely the
existing bounded-return predicate for the real digit dynamics. -/
theorem bounded_return_of_prefix (x : ℝ) (s : ℝ × ℝ) (ds : List ℤ)
    (hb : ∀ k, bounded 906 (run x s (ds.take k)))
    (hend : rectangle x (run x s ds)) :
    InvariantOrbits.BoundedReturn (fun d s => step x s d)
      (bounded 906) (rectangle x) ds s := by
  apply (InvariantOrbits.boundedReturn_iff _ _ _ _ _).mpr
  constructor
  · intro t ht
    obtain ⟨k,_,rfl⟩ := intermediate_prefix _ ds s t ht
    rw [central_run_eq]
    exact hb k
  · rw [central_run_eq]
    exact hend

/-- An arbitrary controlled excursion followed by a verified short exit
constructs the concrete bounded-return certificate used by orbit assembly. -/
theorem excursion_exit_bounded_return {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (s : ℝ × ℝ) (m : ℕ)
    (he : ∀ k ≤ m, bounded 3 (run x s (List.replicate k (-2))))
    (ds : List ℤ) (hd : Admissible ds) (hn : ds.length ≤ 3)
    (hend : rectangle x (run x s (List.replicate m (-2) ++ ds))) :
    InvariantOrbits.BoundedReturn (fun d s => step x s d)
      (bounded 906) (rectangle x) (List.replicate m (-2) ++ ds) s := by
  apply bounded_return_of_prefix x s _
  · exact excursion_exit_prefix_bound hx hx3 s m he ds hd hn
  · exact hend

end ArithmeticTopology.TerminalBounds
#print axioms ArithmeticTopology.TerminalBounds.excursionC_mono
#print axioms ArithmeticTopology.TerminalBounds.excursion_states_bounded
#print axioms ArithmeticTopology.TerminalBounds.bounded_first_crossing
#print axioms ArithmeticTopology.TerminalBounds.step_bound
#print axioms ArithmeticTopology.TerminalBounds.word_bound
#print axioms ArithmeticTopology.TerminalBounds.short_word_bound

#print axioms ArithmeticTopology.TerminalBounds.short_prefix_bound
#print axioms ArithmeticTopology.TerminalBounds.paired_states_bounded
#print axioms ArithmeticTopology.TerminalBounds.excursion_exit_prefix_bound

#print axioms ArithmeticTopology.TerminalBounds.intermediate_prefix
#print axioms ArithmeticTopology.TerminalBounds.bounded_return_of_prefix
#print axioms ArithmeticTopology.TerminalBounds.excursion_exit_bounded_return

#print axioms ArithmeticTopology.TerminalBounds.rectangle_states_bounded
#print axioms ArithmeticTopology.TerminalBounds.cone_states_bounded
