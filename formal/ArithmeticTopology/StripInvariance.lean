import ArithmeticTopology.InvariantOrbits
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Concrete nearest-integer control in the manuscript's complex (V,S) strip.
The digit alphabet and the strip map are explicit; one-step invariance is
proved from the displayed numerical threshold rather than assumed.
-/

noncomputable section
namespace ArithmeticTopology.StripInvariance

def tau (h : ℕ) (r a : ℝ) : ℝ := (2 * h + 1 - 2 * a) / (2 * r ^ 2)
def sigma (h : ℕ) (r : ℝ) : ℝ := (2 * h + 1) / (2 * r)
def strip (h : ℕ) (r a : ℝ) (s : ℝ × ℝ) : Prop :=
  |s.1| < tau h r a ∧ |s.2| < sigma h r
def step (r a : ℝ) (d : ℤ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (r * s.2 - d, (2 * a / r) * (r * s.2 - d) - r * s.1)

/-- Nearest rounding in the open finite-alphabet range stays admissible. -/
theorem nearest_admissible {h : ℕ} {y : ℝ}
    (hy : |y| < (h : ℝ) + 1 / 2) :
    |round y| ≤ (h : ℤ) ∧ |y - (round y : ℝ)| ≤ 1 / 2 := by
  have he := abs_sub_round y
  refine ⟨?_, he⟩
  have hb : |(round y : ℝ)| < (h : ℝ) + 1 := by
    calc
      |(round y : ℝ)| = |y - (y - (round y : ℝ))| := by congr 1; ring
      _ ≤ |y| + |y - (round y : ℝ)| := abs_sub _ _
      _ < (h : ℝ) + 1 := by linarith
  have hi : |round y| < (h : ℤ) + 1 := by exact_mod_cast hb
  omega

/-- The numerical threshold is exactly the room needed for rounding. -/
theorem half_lt_tau {h : ℕ} {r a : ℝ} (hr : 0 < r)
    (hroom : r ^ 2 + 2 * a < 2 * (h : ℝ) + 1) : 1 / 2 < tau h r a := by
  rw [tau, lt_div_iff₀ (by positivity : 0 < 2 * r ^ 2)]
  nlinarith

/-- Exact cancellation of the two strip radii. -/
theorem radii_identity {h : ℕ} {r a : ℝ} (hr : r ≠ 0) :
    a / r + r * tau h r a = sigma h r := by
  unfold tau sigma
  field_simp
  ring

/-- Every point of the explicit open strip has an admissible next digit. -/
theorem strict_strip_step {h : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hroom : r ^ 2 + 2 * a < 2 * (h : ℝ) + 1) {s : ℝ × ℝ}
    (hs : strip h r a s) :
    ∃ d : ℤ, |d| ≤ (h : ℤ) ∧ strip h r a (step r a d s) := by
  have hy : |r * s.2| < (h : ℝ) + 1 / 2 := by
    rw [abs_mul, abs_of_pos hr]
    have hm := mul_lt_mul_of_pos_left hs.2 hr
    have hid : r * sigma h r = (h : ℝ) + 1 / 2 := by
      unfold sigma
      field_simp
      ring
    rwa [hid] at hm
  obtain ⟨hd, hnear⟩ := nearest_admissible hy
  refine ⟨round (r * s.2), hd, ?_⟩
  constructor
  · exact hnear.trans_lt (half_lt_tau hr hroom)
  · change |(2 * a / r) * (r * s.2 - (round (r * s.2) : ℝ)) - r * s.1| < sigma h r
    have hratio : 0 ≤ 2 * a / r := by positivity
    calc
      _ ≤ |(2 * a / r) * (r * s.2 - (round (r * s.2) : ℝ))| + |r * s.1| := abs_sub _ _
      _ = (2 * a / r) * |r * s.2 - (round (r * s.2) : ℝ)| + r * |s.1| := by
        rw [abs_mul, abs_of_nonneg hratio, abs_mul, abs_of_pos hr]
      _ ≤ (2 * a / r) * (1 / 2) + r * |s.1| := by gcongr
      _ = a / r + r * |s.1| := by ring
      _ < a / r + r * tau h r a := by gcongr; exact hs.1
      _ = sigma h r := radii_identity hr.ne'

/-- Actual integer digits construct an infinite orbit inside the explicit strip. -/
theorem strict_strip_orbit {h : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hroom : r ^ 2 + 2 * a < 2 * (h : ℝ) + 1) (s₀ : ℝ × ℝ)
    (hs₀ : strip h r a s₀) :
    ∃ (states : ℕ → ℝ × ℝ) (digits : ℕ → ℤ),
      states 0 = s₀ ∧ (∀ n, strip h r a (states n)) ∧
      (∀ n, |digits n| ≤ (h : ℤ)) ∧
      ∀ n, states (n + 1) = step r a (digits n) (states n) := by
  let D := {d : ℤ // |d| ≤ (h : ℤ)}
  have hn : ∀ s, strip h r a s → ∃ d : D, strip h r a (step r a d.val s) := by
    intro s hs
    obtain ⟨d, hd, hnext⟩ := strict_strip_step hr ha hroom hs
    exact ⟨⟨d, hd⟩, hnext⟩
  obtain ⟨states, digits, hz, hb, ht⟩ :=
    InvariantOrbits.exists_orbit_of_invariant (fun d : D => step r a d.val)
      (strip h r a) hn s₀ hs₀
  exact ⟨states, fun n => (digits n).val, hz, hb, fun n => (digits n).property, ht⟩

/-- At the endpoints of the rounding range choose the inward digit. -/
theorem nearest_closed {h : ℕ} {y : ℝ}
    (hy : |y| ≤ (h : ℝ) + 1 / 2) :
    ∃ d : ℤ, |d| ≤ (h : ℤ) ∧ |y - d| ≤ 1 / 2 := by
  by_cases hi : |y| < (h : ℝ) + 1 / 2
  · exact ⟨round y, nearest_admissible hi⟩
  have he : |y| = (h : ℝ) + 1 / 2 := le_antisymm hy (le_of_not_gt hi)
  by_cases hs : 0 ≤ y
  · refine ⟨(h : ℤ), by simp, ?_⟩
    rw [abs_of_nonneg hs] at he
    rw [abs_le]
    push_cast
    constructor <;> linarith
  · refine ⟨-(h : ℤ), by simp, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hs)] at he
    rw [abs_le]
    push_cast
    constructor <;> linarith

/-- A closed strip gives a strict first-coordinate inequality in one step. -/
theorem closed_strip_step {h : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hroom : r ^ 2 + 2 * a < 2 * (h : ℝ) + 1) {s : ℝ × ℝ}
    (hV : |s.1| ≤ tau h r a) (hS : |s.2| ≤ sigma h r) :
    ∃ d : ℤ, |d| ≤ (h : ℤ) ∧
      |(step r a d s).1| < tau h r a ∧
      |(step r a d s).2| ≤ sigma h r ∧
      (|s.1| < tau h r a → |(step r a d s).2| < sigma h r) := by
  have hy : |r * s.2| ≤ (h : ℝ) + 1 / 2 := by
    rw [abs_mul, abs_of_pos hr]
    have hm := mul_le_mul_of_nonneg_left hS hr.le
    have hid : r * sigma h r = (h : ℝ) + 1 / 2 := by
      unfold sigma
      field_simp
      ring
    rwa [hid] at hm
  obtain ⟨d, hd, hnear⟩ := nearest_closed hy
  have hb : |(step r a d s).2| ≤ a / r + r * |s.1| := by
    change |(2 * a / r) * (r * s.2 - d) - r * s.1| ≤ _
    have hratio : 0 ≤ 2 * a / r := by positivity
    calc
      _ ≤ |(2 * a / r) * (r * s.2 - d)| + |r * s.1| := abs_sub _ _
      _ = (2 * a / r) * |r * s.2 - d| + r * |s.1| := by
        rw [abs_mul, abs_of_nonneg hratio, abs_mul, abs_of_pos hr]
      _ ≤ (2 * a / r) * (1 / 2) + r * |s.1| := by gcongr
      _ = a / r + r * |s.1| := by ring
  refine ⟨d, hd, hnear.trans_lt (half_lt_tau hr hroom), ?_, ?_⟩
  · calc
      _ ≤ a / r + r * |s.1| := hb
      _ ≤ a / r + r * tau h r a := by gcongr
      _ = sigma h r := radii_identity hr.ne'
  · intro hv
    calc
      _ ≤ a / r + r * |s.1| := hb
      _ < a / r + r * tau h r a := by gcongr
      _ = sigma h r := radii_identity hr.ne'

/-- The nearest-digit lift: at most two admissible digits enter the open strip. -/
theorem closed_strip_two_step {h : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hroom : r ^ 2 + 2 * a < 2 * (h : ℝ) + 1) {s : ℝ × ℝ}
    (hV : |s.1| ≤ tau h r a) (hS : |s.2| ≤ sigma h r) :
    ∃ d e : ℤ, |d| ≤ (h : ℤ) ∧ |e| ≤ (h : ℤ) ∧
      strip h r a (step r a e (step r a d s)) := by
  obtain ⟨d, hd, hv, hs, _⟩ := closed_strip_step hr ha hroom hV hS
  obtain ⟨e, he, hv', _, hs'⟩ := closed_strip_step hr ha hroom hv.le hs
  exact ⟨d, e, hd, he, hv', hs' hv⟩

end ArithmeticTopology.StripInvariance

#print axioms ArithmeticTopology.StripInvariance.nearest_admissible
#print axioms ArithmeticTopology.StripInvariance.half_lt_tau
#print axioms ArithmeticTopology.StripInvariance.radii_identity
#print axioms ArithmeticTopology.StripInvariance.strict_strip_step
#print axioms ArithmeticTopology.StripInvariance.strict_strip_orbit
#print axioms ArithmeticTopology.StripInvariance.nearest_closed
#print axioms ArithmeticTopology.StripInvariance.closed_strip_step
#print axioms ArithmeticTopology.StripInvariance.closed_strip_two_step
