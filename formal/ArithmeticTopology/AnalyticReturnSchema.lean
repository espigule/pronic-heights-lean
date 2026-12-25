import ArithmeticTopology.LinearDecisionTree
import ArithmeticTopology.HeightSixAnalyticWords

/-! The finite tree's successful rows are bound to actual legal digit words and
their four reconstructed endpoint halfplanes, by exact decidable equality. -/
namespace ArithmeticTopology.AnalyticReturnSchema
open BivariateInteger LinearHalfplaneCertificate HeightSixAnalyticWords

def pUpper (ds:List ℤ) : Halfplane := ⟨1,0,padded (returnP ds 1)⟩
def pLower (ds:List ℤ) : Halfplane := ⟨-1,0,padded (returnP ds (-1))⟩
def vUpper (ds:List ℤ) : Halfplane := ⟨ds.length,1,padded (returnV ds 1)⟩
def vLower (ds:List ℤ) : Halfplane := ⟨-(ds.length:ℤ),-1,padded (returnV ds (-1))⟩

def wordCheck (ds:List ℤ) (a b c d:Halfplane) : Bool :=
  decide (0<ds.length ∧ ds.length≤7) && ds.all (fun z=>decide (|z|≤6)) &&
    decide (a=pUpper ds ∧ b=pLower ds ∧ c=vUpper ds ∧ d=vLower ds)

noncomputable section
def ReturnHolds (ds:List ℤ) (x P V:ℝ) : Prop :=
  Holds (pUpper ds) x P V ∧ Holds (pLower ds) x P V ∧
    Holds (vUpper ds) x P V ∧ Holds (vLower ds) x P V

def Covered (x P V:ℝ) : Prop := ∃ ds:List ℤ,
  0<ds.length ∧ ds.length≤7 ∧ (∀z∈ds,|z|≤6) ∧ ReturnHolds ds x P V

theorem checked_word {ds:List ℤ} {a b c d:Halfplane}
    (h:wordCheck ds a b c d=true) {x P V:ℝ}
    (ha:Holds a x P V) (hb:Holds b x P V) (hc:Holds c x P V) (hd:Holds d x P V) :
    Covered x P V := by
  simp only [wordCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn0,hn7⟩,hz⟩,hea,heb,hec,hed⟩:=h
  refine ⟨ds,hn0,hn7,?_,?_⟩
  · simpa only [List.all_eq_true,decide_eq_true_eq] using hz
  · exact ⟨hea ▸ ha,heb ▸ hb,hec ▸ hc,hed ▸ hd⟩

end
end ArithmeticTopology.AnalyticReturnSchema
#print axioms ArithmeticTopology.AnalyticReturnSchema.checked_word
