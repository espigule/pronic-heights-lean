import ArithmeticTopology.CentralWords
import ArithmeticTopology.StripInvariance
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Union

noncomputable section
namespace ArithmeticTopology.PronicLatticeObstruction
open CentralWords

def intStep (q : ℤ) (s : ℤ×ℤ) (d : ℤ) : ℤ×ℤ :=
  (q*s.1-d, q*s.2+q*s.1-d)

def intRun (q : ℤ) (s : ℤ×ℤ) : List ℤ → ℤ×ℤ
  | [] => s
  | d::ds => intRun q (intStep q s d) ds

/-- Exact integral realization of the actual parameter iterate. -/
theorem cast_run (q : ℤ) (s : ℤ×ℤ) (ds : List ℤ) :
    run (q:ℝ) ((s.1:ℝ),(s.2:ℝ)) ds =
      (((intRun q s ds).1:ℝ),((intRun q s ds).2:ℝ)) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [run,intRun]
    have he : step (q:ℝ) ((s.1:ℝ),(s.2:ℝ)) d =
        (((intStep q s d).1:ℝ),((intStep q s d).2:ℝ)) := by
      simp [step,intStep]
    rw [he,ih]

private theorem multiple_small {q k : ℤ} (hq : 0<q)
    (hl : -q<q*k) (hu : q*k<q) : k=0 := by
  by_contra hn
  have hk : k≤-1 ∨ 1≤k := by omega
  rcases hk with hk|hk <;> nlinarith

private theorem invariant_step {q : ℤ} (hq : 4≤q) {s : ℤ×ℤ}
    (hc : q ∣ s.2-s.1) (hn : s≠(0,0)) {d : ℤ} (hd : |d|≤q*(q-1)) :
    q ∣ (intStep q s d).2-(intStep q s d).1 ∧ intStep q s d≠(0,0) := by
  constructor
  · refine ⟨s.2,?_⟩
    dsimp [intStep]
    ring
  · intro he
    have hp := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    dsimp [intStep] at hp hv
    have hV : s.2=0 := by nlinarith
    obtain ⟨k,hk⟩ := hc
    have hP : s.1 = q*(-k) := by rw [hV] at hk; linarith
    have hd' := abs_le.mp hd
    have hsmall : -q<s.1 ∧ s.1<q := by constructor <;> nlinarith
    have hz := multiple_small (show 0<q by omega) (hP ▸ hsmall.1) (hP ▸ hsmall.2)
    have hP0 : s.1=0 := by rw [hP,hz]; ring
    exact hn (Prod.ext hP0 hV)

/-- Every admissible reachable integer state has the congruence and avoids zero. -/
theorem integer_invariant {q : ℤ} (hq : 4≤q) (ds : List ℤ)
    (hd : ∀d∈ds, |d|≤q*(q-1)) :
    q ∣ (intRun q (1,1) ds).2-(intRun q (1,1) ds).1 ∧
      intRun q (1,1) ds≠(0,0) := by
  have aux (s : ℤ×ℤ) (hc : q∣s.2-s.1) (hn : s≠(0,0)) :
      q ∣ (intRun q s ds).2-(intRun q s ds).1 ∧ intRun q s ds≠(0,0) := by
    induction ds generalizing s with
    | nil => exact ⟨hc,hn⟩
    | cons d ds ih =>
      have hs := invariant_step hq hc hn (hd d (by simp))
      exact ih (fun e he => hd e (by simp [he])) (intStep q s d) hs.1 hs.2
  exact aux (1,1) (by simp) (by norm_num)

/-- Either the integral V-coordinate is nonzero, or the integral S-coordinate
is separated from zero by at least q. -/
theorem integer_gap {q : ℤ} (hq : 4≤q) (ds : List ℤ)
    (hd : ∀d∈ds, |d|≤q*(q-1)) :
    1≤|(intRun q (1,1) ds).2| ∨
      q≤|(intRun q (1,1) ds).1+(intRun q (1,1) ds).2| := by
  obtain ⟨hc,hn⟩ := integer_invariant hq ds hd
  by_cases hv : (intRun q (1,1) ds).2=0
  · right
    obtain ⟨k,hk⟩ := hc
    rw [hv] at hk ⊢
    simp only [add_zero]
    by_contra hb
    have hb' := abs_lt.mp (lt_of_not_ge hb)
    have hP : (intRun q (1,1) ds).1=q*(-k) := by linarith
    have hz := multiple_small (show 0<q by omega) (hP ▸ hb'.1) (hP ▸ hb'.2)
    exact hn (Prod.ext (by rw [hP,hz]; ring) hv)
  · left
    have ha := abs_pos.mpr hv
    omega

/-- The two literal pronic strip radii at the integer endpoint are strictly
smaller than the two integral coordinate gaps. -/
theorem endpoint_radii {q : ℕ} (hq : 4≤q) :
    StripInvariance.tau (q*(q-1)) q q<1 ∧
      StripInvariance.sigma (q*(q-1)) q<q := by
  have hq' : (4:ℝ)≤q := by exact_mod_cast hq
  have hh : ((q*(q-1):ℕ):ℝ)=(q:ℝ)*((q:ℝ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  constructor
  · rw [StripInvariance.tau,hh,div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [StripInvariance.sigma,hh,div_lt_iff₀ (by positivity)]
    nlinarith

/-- No finite legal word, including the empty word, satisfies the weak trace
bounds at the exact integer endpoint. -/
theorem no_weak_at_integer {q : ℕ} (hq : 4≤q) (ds : List ℤ)
    (hd : ∀d∈ds, |d|≤((q*(q-1):ℕ):ℤ)) :
    ¬ (|(run q (1,1) ds).2|≤StripInvariance.tau (q*(q-1)) q q ∧
       |(run q (1,1) ds).1+(run q (1,1) ds).2|≤StripInvariance.sigma (q*(q-1)) q) := by
  have hh : ((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have hg := integer_gap (q:=(q:ℤ)) (by exact_mod_cast hq) ds (by simpa only [hh] using hd)
  have he := cast_run (q:ℤ) (1,1) ds
  simp only [Int.cast_natCast,Int.cast_one] at he
  have hr := endpoint_radii hq
  intro hb
  rw [he] at hb
  rcases hg with hg|hg
  · have ht : (1:ℝ)≤|((intRun (q:ℤ) (1,1) ds).2:ℝ)| := by exact_mod_cast hg
    linarith [hb.1,hr.1]
  · have hs : (q:ℝ)≤|((intRun (q:ℤ) (1,1) ds).1:ℝ)+((intRun (q:ℤ) (1,1) ds).2:ℝ)| := by
      exact_mod_cast hg
    linarith [hb.2,hr.2]

end ArithmeticTopology.PronicLatticeObstruction
#print axioms ArithmeticTopology.PronicLatticeObstruction.cast_run
#print axioms ArithmeticTopology.PronicLatticeObstruction.integer_invariant
#print axioms ArithmeticTopology.PronicLatticeObstruction.integer_gap
#print axioms ArithmeticTopology.PronicLatticeObstruction.endpoint_radii
#print axioms ArithmeticTopology.PronicLatticeObstruction.no_weak_at_integer
