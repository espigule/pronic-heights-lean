import ArithmeticTopology.Vendor.Harfe.apply_cubical_sperner
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Cubical Poincaré–Miranda and rectangle crossing for continuous planar paths.
The fixed-point input is the proved cubical Sperner theorem in the vendored
module; no fixed-point or planar-separation axiom is assumed. -/

noncomputable section
open Set
namespace ArithmeticTopology.PlanarCrossing

abbrev Cube (n : ℕ) := ↥(@Vendor.Harfe.unit_cube n)
abbrev Interval := ↥(Set.Icc (0 : ℝ) 1)

def intervalZero : Interval := ⟨0, by norm_num⟩
def intervalOne : Interval := ⟨1, by norm_num⟩

/-- A fixed point of clipped negative feedback has zero feedback when its
boundary signs point into the interval. -/
theorem clipped_fixed_point_zero {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h0 : x = 0 → y ≤ 0) (h1 : x = 1 → 0 ≤ y)
    (hfix : max 0 (min 1 (x - y)) = x) : y = 0 := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hx : x < 1 := by
      by_contra hn
      have he : x = 1 := by linarith
      have := h1 he
      linarith
    have hm : x < min 1 (x - y) := lt_min hx (by linarith)
    have hg := lt_of_lt_of_le hm (le_max_right 0 (min 1 (x-y)))
    rw [hfix] at hg
    exact (lt_irrefl x hg).elim
  · exact hy
  · have hx : 0 < x := by
      by_contra hn
      have he : x = 0 := by linarith
      have := h0 he
      linarith
    have hm : min 1 (x - y) < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hg : max 0 (min 1 (x-y)) < x := max_lt hx hm
    rw [hfix] at hg
    exact (lt_irrefl x hg).elim

/-- Cubical Poincaré–Miranda: the continuous coordinate functions have a common
zero when each is nonpositive on its lower face and nonnegative on its upper face. -/
theorem poincare_miranda {n : ℕ} (F : Cube n → Fin n → ℝ) (hF : Continuous F)
    (hlo : ∀ x i, x.1 i = 0 → F x i ≤ 0)
    (hhi : ∀ x i, x.1 i = 1 → 0 ≤ F x i) :
    ∃ x : Cube n, F x = 0 := by
  let g : Cube n → Cube n := fun x =>
    ⟨fun i => max 0 (min 1 (x.1 i - F x i)),
      ⟨fun i => le_max_left _ _,
       fun i => max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).sub
       ((continuous_apply i).comp hF)))
  let G : C(Cube n, Cube n) := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := Vendor.Harfe.fixed_point_unit_cube G
  refine ⟨x, ?_⟩
  funext i
  have hi := congrArg (fun z : Cube n => z.1 i) hx
  change max 0 (min 1 (x.1 i - F x i)) = x.1 i at hi
  exact clipped_fixed_point_zero (x.2.1 i) (x.2.2 i) (hlo x i) (hhi x i) hi

/-- A cube coordinate, regarded as a unit-interval parameter. -/
def coordinateParameter {n : ℕ} (i : Fin n) (x : Cube n) : Interval :=
  ⟨x.1 i, ⟨x.2.1 i, x.2.2 i⟩⟩

theorem continuous_coordinateParameter {n : ℕ} (i : Fin n) :
    Continuous (coordinateParameter i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

/-- A continuous left-to-right path and bottom-to-top path in the same closed
rectangle intersect. Side lengths may vanish; all endpoint and range premises
refer to the actual paths. -/
theorem paths_cross_in_rectangle {a b c d : ℝ}
    (p q : Interval → ℝ × ℝ) (hp : Continuous p) (hq : Continuous q)
    (hpbox : ∀ t, p t ∈ Set.Icc (a,c) (b,d))
    (hqbox : ∀ t, q t ∈ Set.Icc (a,c) (b,d))
    (hpleft : (p intervalZero).1 = a) (hpright : (p intervalOne).1 = b)
    (hqbottom : (q intervalZero).2 = c) (hqtop : (q intervalOne).2 = d) :
    ∃ s t : Interval, p s = q t := by
  let s : Cube 2 → Interval := coordinateParameter 0
  let t : Cube 2 → Interval := coordinateParameter 1
  have hs : Continuous s := continuous_coordinateParameter 0
  have ht : Continuous t := continuous_coordinateParameter 1
  let F : Cube 2 → Fin 2 → ℝ := fun x i =>
    if i = 0 then (p (s x)).1 - (q (t x)).1
    else (q (t x)).2 - (p (s x)).2
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simpa [F, hi] using (hp.fst.comp hs).sub (hq.fst.comp ht)
    · simpa [F, hi] using (hq.snd.comp ht).sub (hp.snd.comp hs)
  have hlo : ∀ x i, x.1 i = 0 → F x i ≤ 0 := by
    intro x i hi
    fin_cases i
    · have hs0 : s x = intervalZero := Subtype.ext hi
      have hq0 := (hqbox (t x)).1.1
      simpa [F, hs0, hpleft] using sub_nonpos.mpr hq0
    · have ht0 : t x = intervalZero := Subtype.ext hi
      have hp0 := (hpbox (s x)).1.2
      simpa [F, ht0, hqbottom] using sub_nonpos.mpr hp0
  have hhi : ∀ x i, x.1 i = 1 → 0 ≤ F x i := by
    intro x i hi
    fin_cases i
    · have hs1 : s x = intervalOne := Subtype.ext hi
      have hq1 := (hqbox (t x)).2.1
      simpa [F, hs1, hpright] using sub_nonneg.mpr hq1
    · have ht1 : t x = intervalOne := Subtype.ext hi
      have hp1 := (hpbox (s x)).2.2
      simpa [F, ht1, hqtop] using sub_nonneg.mpr hp1
  obtain ⟨x, hx⟩ := poincare_miranda F hF hlo hhi
  refine ⟨s x, t x, Prod.ext ?_ ?_⟩
  · have hh := congrArg (fun z : Fin 2 → ℝ => z 0) hx
    simpa [F] using sub_eq_zero.mp hh
  · have hh := congrArg (fun z : Fin 2 → ℝ => z 1) hx
    have he : (q (t x)).2 = (p (s x)).2 := by
      exact sub_eq_zero.mp (by simpa [F] using hh)
    exact he.symm

end ArithmeticTopology.PlanarCrossing

#print axioms ArithmeticTopology.PlanarCrossing.poincare_miranda
#print axioms ArithmeticTopology.PlanarCrossing.paths_cross_in_rectangle
