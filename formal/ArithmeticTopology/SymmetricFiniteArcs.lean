import ArithmeticTopology.FiniteArcAlgebra
import ArithmeticTopology.RootSymmetry
import Mathlib.Tactic.FinCases

noncomputable section
namespace ArithmeticTopology.SymmetricFiniteArcs
open BoundedEscapeChecker FiniteArcAlgebra ReciprocalCurveDegree Set MvPolynomial

def reflect (i : Fin 4) (z : ℂ) : ℂ := ![z,star z,-z,-star z] i

def signedArc (i : Fin 4) (a : Arc) : Arc :=
  if i.val < 2 then a else ⟨-a.x0,-a.x1,a.T0,a.T1⟩

theorem signedArc_valid {a : Arc} (ha : Valid a) (i : Fin 4) : Valid (signedArc i a) := by
  unfold signedArc
  split_ifs <;> simpa [Valid] using ha

theorem reflect_involutive (i : Fin 4) (z : ℂ) : reflect i (reflect i z)=z := by
  fin_cases i <;> simp [reflect]

theorem reflect_zero (i : Fin 4) : reflect i 0=0 := by
  fin_cases i <;> simp [reflect]

theorem reflect_injective (i : Fin 4) : Function.Injective (reflect i) := by
  intro x y he
  simpa only [reflect_involutive] using congrArg (reflect i) he

theorem reflect_continuous (i : Fin 4) : Continuous (reflect i) := by
  change Continuous (fun z => reflect i z)
  fin_cases i <;> dsimp [reflect]
  · exact continuous_id
  · exact Complex.continuous_conj
  · exact continuous_neg
  · exact Complex.continuous_conj.neg

theorem reflected_coordinates {a : Arc} (ha : Valid a) (i : Fin 4) {t : ℝ}
    (ht : t∈Icc 0 1) :
    (reflect i (upperParam a t)).re = arcX (signedArc i a) t ∧
      (reflect i (upperParam a t)).im^2 = arcT (signedArc i a) t := by
  have hs := Real.sq_sqrt (arcT_nonneg ha ht)
  fin_cases i <;> constructor <;>
    simp [reflect,signedArc,upperParam,arcX,arcT] at hs ⊢ <;> first | assumption | ring

def HasDegreeArc (γ : ℝ → ℂ) (D : ℕ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    ∃ p : Bivariate, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ t∈Icc 0 1, eval ![(γ t).re,(γ t).im] p=0

theorem reflected_arc {a : Arc} (ha : Valid a) (i : Fin 4) :
    HasDegreeArc (fun t => reflect i (upperParam a t)) 2 := by
  refine ⟨((reflect_continuous i).comp (upperParam_continuous a)).continuousOn, ?_,
    equation (signedArc i a), equation_nonzero (signedArc_valid ha i), equation_degree _, ?_⟩
  · intro t ht u hu he
    exact upperParam_injective ha ht hu (reflect_injective i he)
  · intro t ht
    obtain ⟨hx,hT⟩ := reflected_coordinates ha i ht
    exact on_equation hx hT

theorem reflected_ne_zero {a : Arc} (ha : Exterior a) (i : Fin 4) {t : ℝ}
    (ht : t∈Icc 0 1) : reflect i (upperParam a t) ≠ 0 := by
  intro he
  exact upperParam_ne_zero ha ht (reflect_injective i (he.trans (reflect_zero i).symm))

theorem reciprocal_reflected_arc {a : Arc} (ha : Valid a) (he : Exterior a) (i : Fin 4) :
    HasDegreeArc (fun t => (reflect i (upperParam a t))⁻¹) 4 := by
  obtain ⟨hc,hi,_⟩ := reflected_arc ha i
  refine ⟨hc.inv₀ (fun _ ht => reflected_ne_zero he i ht), ?_,
    inverseEquation (signedArc i a),inverseEquation_nonzero (signedArc_valid ha i),
    inverseEquation_degree _,?_⟩
  · intro t ht u hu hh
    exact hi ht hu (inv_injective hh)
  · intro t ht
    obtain ⟨hx,hT⟩ := reflected_coordinates ha i ht
    exact on_inverse_equation (reflected_ne_zero he i ht) hx hT

def exteriorCurves (arcs : List Arc) : List (ℝ → ℂ) :=
  arcs.flatMap fun a => (List.finRange 4).map fun i t => reflect i (upperParam a t)

def globalCurves (arcs : List Arc) : List (ℝ → ℂ) :=
  exteriorCurves arcs ++ (exteriorCurves arcs).map (fun γ t => (γ t)⁻¹)

theorem exterior_count (arcs : List Arc) : (exteriorCurves arcs).length=4*arcs.length := by
  induction arcs with
  | nil => simp [exteriorCurves]
  | cons a arcs ih => simp [exteriorCurves] at ih ⊢; omega

theorem global_count (arcs : List Arc) : (globalCurves arcs).length=8*arcs.length := by
  simp only [globalCurves,List.length_append,List.length_map,exterior_count]
  omega

theorem exterior_degree {arcs : List Arc} (ha : ∀a∈arcs,Valid a) {γ : ℝ→ℂ}
    (hγ : γ∈exteriorCurves arcs) : HasDegreeArc γ 2 := by
  obtain ⟨a,ha',hmem⟩ := List.mem_flatMap.mp hγ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
  exact reflected_arc (ha a ha') i

theorem global_degree {arcs : List Arc} (ha : ∀a∈arcs,Valid a)
    (he : ∀a∈arcs,Exterior a) {γ : ℝ→ℂ} (hγ : γ∈globalCurves arcs) : HasDegreeArc γ 4 := by
  rcases List.mem_append.mp hγ with hγ | hγ
  · obtain ⟨hc,hi,p,hp,hd,hz⟩ := exterior_degree ha hγ
    exact ⟨hc,hi,p,hp,hd.trans (by norm_num),hz⟩
  · obtain ⟨δ,hδ,rfl⟩ := List.mem_map.mp hγ
    obtain ⟨a,ha',hmem⟩ := List.mem_flatMap.mp hδ
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
    exact reciprocal_reflected_arc (ha a ha') (he a ha') i

/-- A list member is an actual reflected parametrized arc. -/
theorem reflected_mem {arcs : List Arc} {a : Arc} (ha : a∈arcs) (i : Fin 4) :
    (fun t => reflect i (upperParam a t))∈exteriorCurves arcs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

theorem exterior_excluded {arcs : List Arc} {h : ℤ} (ha : ∀a∈arcs,Valid a)
    (hx : ∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t → z∉coreClosure h)
    {γ : ℝ→ℂ} (hγ : γ∈exteriorCurves arcs) {t : ℝ} (ht : t∈Icc 0 1) : γ t∉coreClosure h := by
  obtain ⟨a,ha',hmem⟩ := List.mem_flatMap.mp hγ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
  have hcoords := upperParam_coordinates (ha a ha') ht
  have h0 := hx a ha' t ht (upperParam a t) hcoords.1 hcoords.2
  have h1 : star (upperParam a t)∉coreClosure h := by
    apply hx a ha' t ht
    · simpa using hcoords.1
    · simpa using hcoords.2
  fin_cases i
  · simpa [reflect] using h0
  · simpa [reflect] using h1
  · simpa [reflect,RootSymmetry.core_neg_iff] using h0
  · simpa [reflect,RootSymmetry.core_neg_iff] using h1

theorem global_excluded {arcs : List Arc} {h : ℤ} (ha : ∀a∈arcs,Valid a)
    (hx : ∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t → z∉coreClosure h)
    {γ : ℝ→ℂ} (hγ : γ∈globalCurves arcs) {t : ℝ} (ht : t∈Icc 0 1) : γ t∉coreClosure h := by
  rcases List.mem_append.mp hγ with hγ | hγ
  · exact exterior_excluded ha hx hγ ht
  · obtain ⟨δ,hδ,rfl⟩ := List.mem_map.mp hγ
    exact fun hc => exterior_excluded ha hx hδ ht ((coreClosure_inv_iff h (δ t)).mp hc)

def Covered (curves : List (ℝ→ℂ)) (z : ℂ) : Prop :=
  ∃γ∈curves,∃t∈Icc (0:ℝ) 1,γ t=z

theorem trace_covered {arcs : List Arc} {a : Arc} (ha : a∈arcs)
    {t : ℝ} (ht : t∈Icc 0 1) {z : ℂ} (hx : z.re=arcX a t) (hT : z.im^2=arcT a t) :
    Covered (exteriorCurves arcs) z := by
  have hs : Real.sqrt (arcT a t)=|z.im| := by rw [←hT,Real.sqrt_sq_eq_abs]
  by_cases hi : 0≤z.im
  · refine ⟨_,reflected_mem ha 0,t,ht,?_⟩
    apply Complex.ext
    · simpa [reflect,upperParam] using hx.symm
    · simp [reflect,upperParam,hs,abs_of_nonneg hi]
  · refine ⟨_,reflected_mem ha 1,t,ht,?_⟩
    apply Complex.ext
    · simpa [reflect,upperParam] using hx.symm
    · simp [reflect,upperParam,hs,abs_of_nonpos (le_of_not_ge hi)]

theorem inverse_covered {arcs : List Arc} {z : ℂ}
    (hz : Covered (exteriorCurves arcs) z) : Covered (globalCurves arcs) z⁻¹ := by
  obtain ⟨γ,hγ,t,ht,rfl⟩ := hz
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨γ,hγ,rfl⟩),t,ht,rfl⟩

def negIndex (i : Fin 4) : Fin 4 := ![2,3,0,1] i

theorem reflect_neg (i : Fin 4) (z : ℂ) : reflect (negIndex i) z = -reflect i z := by
  fin_cases i <;> simp [reflect,negIndex]

theorem negative_covered {arcs : List Arc} {z : ℂ}
    (hz : Covered (exteriorCurves arcs) z) : Covered (exteriorCurves arcs) (-z) := by
  obtain ⟨γ,hγ,t,ht,rfl⟩ := hz
  obtain ⟨a,ha,hmem⟩ := List.mem_flatMap.mp hγ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
  exact ⟨_,reflected_mem ha (negIndex i),t,ht,reflect_neg i _⟩

theorem exterior_global_covered {arcs : List Arc} {z : ℂ}
    (hz : Covered (exteriorCurves arcs) z) : Covered (globalCurves arcs) z := by
  obtain ⟨γ,hγ,t,ht,he⟩ := hz
  exact ⟨γ,List.mem_append_left _ hγ,t,ht,he⟩

end ArithmeticTopology.SymmetricFiniteArcs
