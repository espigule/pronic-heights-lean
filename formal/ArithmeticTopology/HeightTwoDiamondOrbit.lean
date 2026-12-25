import ArithmeticTopology.HeightTwoDiamond
import ArithmeticTopology.TerminalBounds
import ArithmeticTopology.Continuation

/-! Actual bounded height-two continuations from finite diamond returns. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoDiamondOrbit
open CentralWords HeightTwoDiamond TerminalBounds

abbrev Digit := {d:ℤ // |d|≤2}
def ReturnAt (x : ℝ) : Prop :=
  ∀s:ℝ×ℝ, diamond s → ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
    0<ds.length ∧ ds.length≤10 ∧ diamond (run x s ds)
def HasBoundedOrbit (x : ℝ) (s : ℝ×ℝ) : Prop :=
  ∃B:ℝ, ∃states:ℕ→ℝ×ℝ, ∃digits:ℕ→ℤ,
    states 0=s ∧ (∀n,bounded B (states n)) ∧ (∀n,|digits n|≤2) ∧
      ∀n,states (n+1)=step x (states n) (digits n)

theorem short_prefix_bound {x : ℝ} (hx : 0≤x) (hx2 : x≤2) (s : ℝ×ℝ)
    (hs : diamond s) (ds : List ℤ) (hd : HeightTwoDiamond.Admissible ds)
    (hlen : ds.length≤10) (k : ℕ) :
    bounded (wordRadius 3 10) (run x s (ds.take k)) := by
  have hadm : CentralWords.Admissible (ds.take k) := by
    intro d hm
    have hh := abs_le.mp (hd d (List.mem_of_mem_take hm))
    constructor <;> omega
  have hb := word_bound hx (by linarith : x≤3) (by norm_num : (0:ℝ)≤3)
    s (diamond_bounds hs) (ds.take k) hadm
  have hp : (6:ℝ)^(ds.take k).length≤6^10 :=
    pow_le_pow_right₀ (by norm_num) ((List.length_take_le' k ds).trans hlen)
  have hr : wordRadius 3 (ds.take k).length≤wordRadius 3 10 := by
    unfold wordRadius
    linarith
  exact ⟨hb.1.trans hr,hb.2.trans hr⟩

private theorem bounded_return (x : ℝ) (s : ℝ×ℝ) (ds : List ℤ)
    (hb : ∀k,bounded (wordRadius 3 10) (run x s (ds.take k)))
    (he : diamond (run x s ds)) :
    InvariantOrbits.BoundedReturn (fun d s=>step x s d)
      (bounded (wordRadius 3 10)) diamond ds s := by
  induction ds generalizing s with
  | nil => exact he
  | cons d ds ih =>
    refine ⟨by simpa using hb 0,?_⟩
    apply ih (step x s d) _ he
    intro k
    simpa only [List.take_succ_cons,run] using hb (k+1)

private theorem lift_return {x : ℝ} (ds : List ℤ) (s : ℝ×ℝ)
    (hd : HeightTwoDiamond.Admissible ds)
    (hr : InvariantOrbits.BoundedReturn (fun d s=>step x s d)
      (bounded (wordRadius 3 10)) diamond ds s) :
    ∃es:List Digit, es.length=ds.length ∧
      InvariantOrbits.BoundedReturn (fun d:Digit=>fun s=>step x s d.val)
        (bounded (wordRadius 3 10)) diamond es s := by
  induction ds generalizing s with
  | nil => exact ⟨[],rfl,hr⟩
  | cons d ds ih =>
    have hd' : HeightTwoDiamond.Admissible ds := fun e he=>hd e (by simp [he])
    obtain ⟨es,hlen,hret⟩ := ih (step x s d) hd' hr.2
    exact ⟨(⟨d,hd d (by simp)⟩:Digit)::es,by simpa using hlen,hr.1,hret⟩

/-- The actual finite return words construct a genuinely bounded infinite
integer-digit orbit; every intermediate state is controlled. -/
theorem diamond_bounded_orbit {x : ℝ} (hx : 0≤x) (hx2 : x≤2)
    (hreturn : ReturnAt x) (s : ℝ×ℝ) (hs : diamond s) : HasBoundedOrbit x s := by
  have hQB : ∀s,diamond s → bounded (wordRadius 3 10) s := by
    intro s hs
    have hh := diamond_bounds hs
    have hR : (3:ℝ)≤wordRadius 3 10 := by norm_num [wordRadius]
    exact ⟨hh.1.trans hR,hh.2.trans hR⟩
  have hret : ∀s,diamond s → ∃d:Digit, ∃ds:List Digit,
      InvariantOrbits.BoundedReturn (fun d:Digit=>fun s=>step x s d.val)
        (bounded (wordRadius 3 10)) diamond (d::ds) s := by
    intro s hs
    obtain ⟨ds,hd,hn,hlen,he⟩ := hreturn s hs
    have hb := bounded_return x s ds (short_prefix_bound hx hx2 s hs ds hd hlen) he
    obtain ⟨es,hel,hret⟩ := lift_return ds s hd hb
    cases es with
    | nil => simp at hel; omega
    | cons d es => exact ⟨d,es,hret⟩
  obtain ⟨states,digits,hzero,hbound,hstep⟩ :=
    InvariantOrbits.exists_orbit_of_bounded_returns
      (fun d:Digit=>fun s=>step x s d.val) (bounded (wordRadius 3 10)) diamond hQB hret s hs
  exact ⟨wordRadius 3 10,states,fun n=>(digits n).val,hzero,hbound,
    fun n=>(digits n).property,hstep⟩

/-- Any finite legal entry can be prepended, with a finite enlarged bound. -/
theorem prepend (x : ℝ) (s : ℝ×ℝ) (ds : List ℤ)
    (hd : HeightTwoDiamond.Admissible ds) (he : HasBoundedOrbit x (run x s ds)) :
    HasBoundedOrbit x s := by
  induction ds generalizing s with
  | nil => exact he
  | cons d ds ih =>
    have ht : HeightTwoDiamond.Admissible ds := fun e hm=>hd e (by simp [hm])
    obtain ⟨B,states,digits,hzero,hbound,hadm,hstep⟩ := ih (step x s d) ht he
    let C := max B (max |s.1| |s.2|)
    refine ⟨C,(fun n=>Nat.casesOn n s states),(fun n=>Nat.casesOn n d digits),rfl,?_,?_,?_⟩
    · intro n
      cases n with
      | zero => exact ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
      | succ n => exact ⟨(hbound n).1.trans (le_max_left _ _),(hbound n).2.trans (le_max_left _ _)⟩
    · intro n
      cases n with
      | zero => exact hd d (by simp)
      | succ n => exact hadm n
    · intro n
      cases n with
      | zero => exact hzero
      | succ n => exact hstep n

/-- A bounded orbit from(1,1) gives the actual normalized complex double zero. -/
theorem complex_double_zero {x : ℝ} (hx : 1<x) (ho : HasBoundedOrbit x (1,1)) :
    ∃d:ℕ→ℤ, (∀n,|d n|≤2) ∧
      Continuation.complexDigitFunction (fun n=>(d n:ℝ)) (x⁻¹:ℝ)=0 ∧
      HasDerivAt (Continuation.complexDigitFunction (fun n=>(d n:ℝ))) 0 (x⁻¹:ℝ) := by
  obtain ⟨B,states,digits,hzero,hbound,hadm,hstep⟩ := ho
  have hP n : (states (n+1)).1=x*(states n).1-(digits n:ℝ) := congrArg Prod.fst (hstep n)
  have hV n : (states (n+1)).2=x*(states n).2+(states (n+1)).1 := by
    have hh := congrArg Prod.snd (hstep n)
    dsimp only [step] at hh
    rw [hP n]
    linarith
  have hd n : |(digits n:ℝ)|≤2 := by exact_mod_cast hadm n
  refine ⟨digits,hadm,?_⟩
  exact Continuation.bounded_jet_complex_double_zero hx ⟨hP,hV⟩
    (fun n=>(hbound n).1) (fun n=>(hbound n).2) hd
    (congrArg Prod.fst hzero) (congrArg Prod.snd hzero)

/-- Concrete finite entry plus the actual diamond return property produces
bounded integer coefficients and a complex double zero, without an orbit premise. -/
theorem of_entry {x : ℝ} (hx : 1<x) (hx2 : x≤2) (hreturn : ReturnAt x)
    (he : ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ diamond (run x (1,1) ds)) :
    ∃d:ℕ→ℤ, (∀n,|d n|≤2) ∧
      Continuation.complexDigitFunction (fun n=>(d n:ℝ)) (x⁻¹:ℝ)=0 ∧
      HasDerivAt (Continuation.complexDigitFunction (fun n=>(d n:ℝ))) 0 (x⁻¹:ℝ) := by
  obtain ⟨ds,hd,he⟩ := he
  exact complex_double_zero hx (prepend x (1,1) ds hd
    (diamond_bounded_orbit (by linarith) hx2 hreturn _ he))

end ArithmeticTopology.HeightTwoDiamondOrbit
#print axioms ArithmeticTopology.HeightTwoDiamondOrbit.short_prefix_bound
#print axioms ArithmeticTopology.HeightTwoDiamondOrbit.diamond_bounded_orbit
#print axioms ArithmeticTopology.HeightTwoDiamondOrbit.prepend
#print axioms ArithmeticTopology.HeightTwoDiamondOrbit.complex_double_zero
#print axioms ArithmeticTopology.HeightTwoDiamondOrbit.of_entry
