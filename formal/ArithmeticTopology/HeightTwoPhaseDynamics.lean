import ArithmeticTopology.HeightTwoDiamond
import Mathlib.Algebra.Order.Archimedean.Basic

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseDynamics
open CentralWords HeightTwoDiamond

def cubic (x : ℝ) : ℝ := x^3-x^2-x-1
def denom (x : ℝ) : ℝ := x^3-1
def fixedP (x : ℝ) : ℝ := -(x^2+x+2)/denom x
def fixedV (x : ℝ) : ℝ := (x^4+4*x^3+3*x^2+2*x+2)/(denom x)^2
def pi (x : ℝ) : ℝ := (cubic x)^2/denom x
def omega (x : ℝ) : ℝ := pi x+x*(2*cubic x*(3*x^2-2*x-1)*denom x-
  3*x^2*(cubic x)^2)/(denom x)^2

def blocks : ℕ → List ℤ
  | 0 => []
  | n+1 => blocks n ++ [-1,-1,-2]
def entryWord (m : ℕ) : List ℤ := [2,1,-1] ++ blocks m

theorem denom_pos {x : ℝ} (hx : 1<x) : 0<denom x := by
  have hpow : 1<x^3 := one_lt_pow₀ hx (by decide)
  exact sub_pos.mpr hpow

theorem blocks_admissible (m : ℕ) : HeightTwoDiamond.Admissible (blocks m) := by
  induction m with
  | zero => simp [HeightTwoDiamond.Admissible,blocks]
  | succ m ih =>
    intro d hd
    rcases List.mem_append.mp hd with ha|hb
    · exact ih d ha
    · norm_num at hb
      rcases hb with rfl|rfl <;> norm_num

theorem prefix_admissible (m : ℕ) : HeightTwoDiamond.Admissible (entryWord m) := by
  intro d hd
  rcases List.mem_append.mp hd with ha|hb
  · norm_num at ha
    rcases ha with rfl|rfl|rfl <;> norm_num
  · exact blocks_admissible m d hb

theorem prefix_nonempty (m : ℕ) : 0<(entryWord m).length := by
  simp [entryWord]

theorem block_formula (x : ℝ) (s : ℝ×ℝ) :
    run x s [-1,-1,-2] =
      (x^3*s.1+x^2+x+2,
       x^3*(s.2+3*s.1)+3*x^2+2*x+2) := by
  apply Prod.ext <;> norm_num [run,step] <;> ring

theorem initial_formula (x : ℝ) :
    run x (1,1) [2,1,-1] =
      (x^3-2*x^2-x+1,4*x^3-6*x^2-2*x+1) := by
  apply Prod.ext <;> norm_num [run,step] <;> ring

theorem block_centered {x : ℝ} (hx : denom x≠0) (s : ℝ×ℝ) :
    run x s [-1,-1,-2] =
      (fixedP x+x^3*(s.1-fixedP x),
       fixedV x+x^3*(s.2-fixedV x+3*(s.1-fixedP x))) := by
  rw [block_formula]
  apply Prod.ext <;> dsimp [fixedP,fixedV] <;> field_simp [hx] <;>
    dsimp [denom] <;> ring

theorem initial_centered {x : ℝ} (hx : denom x≠0) :
    run x (1,1) [2,1,-1] = (fixedP x+pi x,fixedV x+omega x) := by
  rw [initial_formula]
  apply Prod.ext <;> dsimp [fixedP,fixedV,pi,omega] <;> field_simp [hx] <;>
    dsimp [denom,cubic] <;> ring

/-- The repeated block formula is an identity for the actual digit iteration. -/
theorem run_blocks {x : ℝ} (hx : denom x≠0) (s : ℝ×ℝ) (m : ℕ) :
    run x s (blocks m) =
      (fixedP x+x^(3*m)*(s.1-fixedP x),
       fixedV x+x^(3*m)*(s.2-fixedV x+3*(m:ℝ)*(s.1-fixedP x))) := by
  induction m with
  | zero => apply Prod.ext <;> simp [blocks,run]
  | succ m ih =>
    rw [blocks,run_append,ih,block_centered hx]
    have hp : x^(3*(m+1))=x^(3*m)*x^3 := by rw [Nat.mul_add,pow_add]
    apply Prod.ext <;> dsimp <;> rw [hp] <;> push_cast <;> ring

/-- Exact finite-scale Tribonacci entry state in the marked (P,V) coordinates. -/
theorem centered_prefix {x : ℝ} (hx : denom x≠0) (m : ℕ) :
    run x (1,1) (entryWord m) =
      (fixedP x+x^(3*m)*pi x,
       fixedV x+x^(3*m)*(omega x+3*(m:ℝ)*pi x)) := by
  rw [entryWord,run_append,initial_centered hx,run_blocks hx]
  apply Prod.ext <;> dsimp <;> ring

theorem cubic_factor {r x : ℝ} (hr : cubic r=0) :
    cubic x=(x-r)*(x^2+(r-1)*x+r^2-r-1) := by
  dsimp [cubic] at hr ⊢
  nlinarith

end ArithmeticTopology.HeightTwoPhaseDynamics
