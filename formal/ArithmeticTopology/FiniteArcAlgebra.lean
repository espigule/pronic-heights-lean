import ArithmeticTopology.BoundedEscapeChecker
import ArithmeticTopology.ReciprocalCurveDegree

/-! Literal affine (x,y²) arcs, with injective parametrizations and nonzero
quadratic equations. Their inverses have nonzero degree-at-most-four equations. -/
noncomputable section
namespace ArithmeticTopology.FiniteArcAlgebra
open BoundedEscapeChecker ReciprocalCurveDegree MvPolynomial Set

def Valid (arc : Arc) : Prop :=
  0 ≤ arc.T0 ∧ 0 ≤ arc.T1 ∧ (arc.x0 ≠ arc.x1 ∨ arc.T0 ≠ arc.T1)
instance (arc : Arc) : Decidable (Valid arc) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coefficientC (arc : Arc) : ℝ :=
  ((arc.x1:ℝ)-arc.x0)*arc.T0-((arc.T1:ℝ)-arc.T0)*arc.x0

def coefficientA (arc : Arc) : ℝ := (arc.T1:ℝ)-arc.T0

def coefficientF (arc : Arc) : ℝ := -((arc.x1:ℝ)-arc.x0)

def equation (arc : Arc) : Bivariate :=
  quadratic (coefficientC arc) (coefficientA arc) 0 0 0 (coefficientF arc)

def inverseEquation (arc : Arc) : Bivariate :=
  reciprocal (coefficientC arc) (coefficientA arc) 0 0 0 (coefficientF arc)

theorem equation_degree (arc : Arc) : (equation arc).totalDegree ≤ 2 :=
  quadratic_degree _ _ _ _ _ _
theorem inverseEquation_degree (arc : Arc) : (inverseEquation arc).totalDegree ≤ 4 :=
  reciprocal_degree _ _ _ _ _ _

private theorem coefficients_nonzero {arc : Arc} (ha : Valid arc) :
    ¬ (coefficientC arc=0 ∧ coefficientA arc=0 ∧ (0:ℝ)=0 ∧
      (0:ℝ)=0 ∧ (0:ℝ)=0 ∧ coefficientF arc=0) := by
  intro he
  have hT : arc.T1=arc.T0 := by exact_mod_cast sub_eq_zero.mp he.2.1
  have hx : arc.x1=arc.x0 := by
    have hh : (arc.x1:ℝ)-(arc.x0:ℝ)=0 := neg_eq_zero.mp he.2.2.2.2.2
    exact_mod_cast sub_eq_zero.mp hh
  exact ha.2.2.elim (fun h => h hx.symm) (fun h => h hT.symm)

theorem equation_nonzero {arc : Arc} (ha : Valid arc) : equation arc ≠ 0 :=
  quadratic_nonzero (coefficients_nonzero ha)
theorem inverseEquation_nonzero {arc : Arc} (ha : Valid arc) : inverseEquation arc ≠ 0 :=
  reciprocal_nonzero (coefficients_nonzero ha)

theorem on_equation {arc : Arc} {t : ℝ} {z : ℂ}
    (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    eval ![z.re,z.im] (equation arc)=0 := by
  simp only [equation,quadratic,map_add,map_mul,map_pow,eval_C,eval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  rw [hx,hT]
  dsimp [coefficientA,coefficientC,coefficientF,arcX,arcT]
  ring

theorem on_inverse_equation {arc : Arc} {t : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    eval ![z⁻¹.re,z⁻¹.im] (inverseEquation arc)=0 := by
  apply (complex_reciprocal_zero_iff _ _ _ _ _ _ (inv_ne_zero hz)).mpr
  simpa only [inv_inv] using on_equation hx hT

def upperParam (arc : Arc) (t : ℝ) : ℂ := ⟨arcX arc t,Real.sqrt (arcT arc t)⟩

theorem upperParam_continuous (arc : Arc) : Continuous (upperParam arc) := by
  have he : upperParam arc = fun t => (arcX arc t:ℂ) +
      (Real.sqrt (arcT arc t):ℂ)*Complex.I := by
    funext t
    apply Complex.ext <;> simp [upperParam]
  rw [he]
  unfold arcX arcT
  fun_prop

theorem arcT_nonneg {arc : Arc} (ha : Valid arc) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ arcT arc t := by
  have h0 : (0:ℝ) ≤ arc.T0 := by exact_mod_cast ha.1
  have h1 : (0:ℝ) ≤ arc.T1 := by exact_mod_cast ha.2.1
  dsimp [arcT]
  nlinarith [mul_nonneg ht.1 h1,mul_nonneg (sub_nonneg.mpr ht.2) h0]

theorem upperParam_injective {arc : Arc} (ha : Valid arc) :
    InjOn (upperParam arc) (Icc 0 1) := by
  intro t ht u hu he
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  change arcX arc t=arcX arc u at hx
  change Real.sqrt (arcT arc t)=Real.sqrt (arcT arc u) at hy
  have hT : arcT arc t=arcT arc u := by
    calc
      arcT arc t = (Real.sqrt (arcT arc t))^2 := (Real.sq_sqrt (arcT_nonneg ha ht)).symm
      _ = (Real.sqrt (arcT arc u))^2 := congrArg (fun x:ℝ=>x^2) hy
      _ = arcT arc u := Real.sq_sqrt (arcT_nonneg ha hu)
  dsimp [arcX] at hx
  dsimp [arcT] at hT
  rcases ha.2.2 with hxx | hTT
  · have hn : (arc.x1:ℝ)-(arc.x0:ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hxx)
    exact (mul_left_cancel₀ hn (by linarith : ((arc.x1:ℝ)-arc.x0)*t=((arc.x1:ℝ)-arc.x0)*u))
  · have hn : (arc.T1:ℝ)-(arc.T0:ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hTT)
    exact (mul_left_cancel₀ hn (by linarith : ((arc.T1:ℝ)-arc.T0)*t=((arc.T1:ℝ)-arc.T0)*u))

theorem upperParam_coordinates {arc : Arc} (ha : Valid arc) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (upperParam arc t).re=arcX arc t ∧ (upperParam arc t).im^2=arcT arc t :=
  ⟨rfl,Real.sq_sqrt (arcT_nonneg ha ht)⟩

def Exterior (arc : Arc) : Prop := 1 < arc.x0 ∧ 1 < arc.x1
instance (arc : Arc) : Decidable (Exterior arc) := inferInstanceAs (Decidable (_ ∧ _))

theorem upperParam_ne_zero {arc : Arc} (ha : Exterior arc) {t : ℝ}
    (ht : t ∈ Icc 0 1) : upperParam arc t ≠ 0 := by
  have h0 : (1:ℝ) < arc.x0 := by exact_mod_cast ha.1
  have h1 : (1:ℝ) < arc.x1 := by exact_mod_cast ha.2
  have hp : 1 < arcX arc t := by
    dsimp [arcX]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h1.le),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.le)]
  intro he
  have hz := congrArg Complex.re he
  change arcX arc t=0 at hz
  linarith

theorem inverseParam_continuous {arc : Arc} (ha : Exterior arc) :
    ContinuousOn (fun t => (upperParam arc t)⁻¹) (Icc 0 1) :=
  (upperParam_continuous arc).continuousOn.inv₀ (fun _ ht => upperParam_ne_zero ha ht)

theorem inverseParam_injective {arc : Arc} (ha : Valid arc) :
    InjOn (fun t => (upperParam arc t)⁻¹) (Icc 0 1) := by
  intro t ht u hu he
  exact upperParam_injective ha ht hu (inv_injective he)

end ArithmeticTopology.FiniteArcAlgebra
