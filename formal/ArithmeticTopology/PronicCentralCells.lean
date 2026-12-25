import ArithmeticTopology.PronicFixedCells
import ArithmeticTopology.PronicPError

noncomputable section
namespace ArithmeticTopology.PronicCentralCells
open PronicFixedCells CentralWords

def traceStep (q d : ℝ) (c : Cell) : Cell :=
  ⟨q*c.s-d,2*(q*c.s-d)-q*c.v,q*c.slope,c.eta⟩
def evolve (q : ℝ) (ds : List ℝ) (c : Cell) : Cell := ds.foldl (fun c d => traceStep q d c) c

def baseP (q eta : ℝ) : Cell :=
  ⟨(q-2)/(q-1)+q*(2-q)/(4*(q-1)^2),
   -(q-2)^2/(q-1)+q*(3-2*q)/(4*(q-1)^2),q/(q-1),eta⟩
def basePhi (q k eta : ℝ) : Cell :=
  let common := (q+1)/(q-1)+q^2*(3-2*q)/(4*(q-1)^2)
  ⟨-q/(q-1)+common+k,q*(q-2)/(q-1)+common-q^2/(4*(q-1))+2*k,q^2/(q-1),eta⟩
def P (q : ℝ) (ds : List ℝ) (eta : ℝ) : Cell := evolve q ds (baseP q eta)
def Phi (q k : ℝ) (ds : List ℝ) (eta : ℝ) : Cell := evolve q ds (basePhi q k eta)
def depthScale (q : ℝ) (m : ℕ) := (2:ℝ)^(m-2)/(2*q-1)^(m-1)
def etaP (q : ℝ) (m : ℕ) := (5*(1+(m:ℝ)/13)+13)*depthScale q m
def etaPhi (q : ℝ) (m : ℕ) := (5*(m:ℝ)+23)*depthScale q m/q

/-- The affine trace model is preserved by the actual integer-digit recurrence. -/
theorem evolve_coordinates (q T : ℝ) (ds : List ℤ) (s : ℝ×ℝ) (c : Cell)
    (hv : s.2=c.v-c.slope*T) (hs : s.1+s.2=c.s-c.slope*T) :
    (run q s ds).2=(evolve q (ds.map (fun d => (d:ℝ))) c).v-
        (evolve q (ds.map (fun d => (d:ℝ))) c).slope*T ∧
    (run q s ds).1+(run q s ds).2=(evolve q (ds.map (fun d => (d:ℝ))) c).s-
        (evolve q (ds.map (fun d => (d:ℝ))) c).slope*T := by
  induction ds generalizing s c with
  | nil => exact ⟨hv,hs⟩
  | cons d ds ih =>
    simp only [run,List.map_cons,evolve,List.foldl_cons]
    apply ih (step q s d) (traceStep q d c)
    · dsimp only [step,traceStep]
      nlinarith only [congrArg (fun z : ℝ => q*z) hs]
    · dsimp only [step,traceStep]
      nlinarith only [congrArg (fun z : ℝ => q*z) hv,congrArg (fun z : ℝ => q*z) hs]

/-- The P-cell is exactly the limiting trace of the actual parabolic P-word. -/
theorem baseP_coordinates (q : ℤ) (T eta : ℝ) (hq : (q:ℝ)-1≠0) :
    (PronicPError.limitP q T).2=(baseP q eta).v-(baseP q eta).slope*T ∧
    (PronicPError.limitP q T).1+(PronicPError.limitP q T).2=
      (baseP q eta).s-(baseP q eta).slope*T := by
  dsimp only [PronicPError.limitP,baseP]
  simp only [PronicParabolicWords.b,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  constructor <;> field_simp [hq] <;> ring

end ArithmeticTopology.PronicCentralCells
#print axioms ArithmeticTopology.PronicCentralCells.evolve_coordinates
#print axioms ArithmeticTopology.PronicCentralCells.baseP_coordinates
