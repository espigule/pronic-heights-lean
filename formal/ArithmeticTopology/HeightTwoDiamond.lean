import ArithmeticTopology.CentralWords
import Mathlib.Tactic.Positivity

/-! The fixed height-two diamond in the actual marked-jet coordinates. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoDiamond
open CentralWords

def coord (s : ℝ×ℝ) : ℝ×ℝ := (5*s.2/7,2*s.1/3+7*s.2/15)
def state (u v : ℝ) : ℝ×ℝ := (-49*u/50+3*v/2,7*u/5)
def diamond (s : ℝ×ℝ) : Prop := |(coord s).1|+|(coord s).2|≤1
def Admissible (ds : List ℤ) : Prop := ∀d∈ds, |d|≤2

theorem state_coord (s : ℝ×ℝ) : state (coord s).1 (coord s).2=s := by
  apply Prod.ext <;> dsimp [state,coord] <;> ring

theorem coord_state (u v : ℝ) : coord (state u v)=(u,v) := by
  apply Prod.ext <;> dsimp [state,coord] <;> ring

theorem coord_step (x : ℝ) (s : ℝ×ℝ) (d : ℤ) :
    coord (step x s d)=
      (x*(3*(coord s).1/10+15*(coord s).2/14)-5*d/7,
       x*(-343*(coord s).1/750+17*(coord s).2/10)-17*d/15) := by
  apply Prod.ext <;> dsimp [coord,step] <;> ring

theorem run_neg (x : ℝ) (s : ℝ×ℝ) (ds : List ℤ) :
    run x (-s) (ds.map Neg.neg) = -(run x s ds) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,run]
    have he : step x (-s) (-d)=-(step x s d) := by
      apply Prod.ext <;> dsimp [step] <;> push_cast <;> ring
    rw [he,ih]

theorem diamond_neg (s : ℝ×ℝ) : diamond (-s)↔diamond s := by
  unfold diamond coord
  dsimp
  simp only [mul_neg,neg_div,←neg_add,abs_neg]

theorem diamond_bounds {s : ℝ×ℝ} (hs : diamond s) : |s.1|≤3 ∧ |s.2|≤3 := by
  have h1 : |(coord s).1|≤1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hs
  have h2 : |(coord s).2|≤1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hs
  obtain ⟨hu0,hu1⟩ := abs_le.mp h1
  obtain ⟨hv0,hv1⟩ := abs_le.mp h2
  have he := state_coord s
  have hp := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp [state] at hp hv
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A certified return on the closed right half of the diamond gives a
return on the entire diamond by reflecting the actual integer word. -/
theorem return_of_half {x : ℝ}
    (hhalf : ∀u v:ℝ, 0≤u → u≤1 → u-1≤v → v≤1-u →
      ∃ds:List ℤ, Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
        diamond (run x (state u v) ds)) :
    ∀s:ℝ×ℝ, diamond s → ∃ds:List ℤ, Admissible ds ∧
      0<ds.length ∧ ds.length≤10 ∧ diamond (run x s ds) := by
  have hpos (s:ℝ×ℝ) (hs:diamond s) (hu:0≤(coord s).1) :
      ∃ds:List ℤ, Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧ diamond (run x s ds) := by
    have hu1 : (coord s).1≤1 := by
      have hh := abs_nonneg (coord s).2
      dsimp [diamond] at hs
      rw [abs_of_nonneg hu] at hs
      linarith
    have hv : |(coord s).2|≤1-(coord s).1 := by
      dsimp [diamond] at hs
      rw [abs_of_nonneg hu] at hs
      linarith
    obtain ⟨ds,hd,hn,hl,hr⟩ := hhalf (coord s).1 (coord s).2 hu hu1
      (by have := (abs_le.mp hv).1; linarith) (abs_le.mp hv).2
    exact ⟨ds,hd,hn,hl,by simpa only [state_coord] using hr⟩
  intro s hs
  by_cases hu : 0≤(coord s).1
  · exact hpos s hs hu
  · have hn : 0≤(coord (-s)).1 := by
      dsimp [coord] at hu ⊢
      linarith
    obtain ⟨ds,hd,hl,hu,hr⟩ := hpos (-s) ((diamond_neg s).mpr hs) hn
    refine ⟨ds.map Neg.neg,?_,by simpa,by simpa,?_⟩
    · intro d hm
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      simpa only [abs_neg] using hd e he
    · have hrun := run_neg x (-s) ds
      simp only [neg_neg] at hrun
      rw [hrun]
      exact (diamond_neg _).mpr hr

end ArithmeticTopology.HeightTwoDiamond
#print axioms ArithmeticTopology.HeightTwoDiamond.state_coord
#print axioms ArithmeticTopology.HeightTwoDiamond.coord_state
#print axioms ArithmeticTopology.HeightTwoDiamond.coord_step
#print axioms ArithmeticTopology.HeightTwoDiamond.run_neg
#print axioms ArithmeticTopology.HeightTwoDiamond.diamond_neg
#print axioms ArithmeticTopology.HeightTwoDiamond.diamond_bounds
#print axioms ArithmeticTopology.HeightTwoDiamond.return_of_half
