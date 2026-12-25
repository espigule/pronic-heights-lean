import ArithmeticTopology.PronicCentralWords
import ArithmeticTopology.PronicSuffixStability

noncomputable section
namespace ArithmeticTopology.PronicTranslatedWords
open CentralWords PronicParabolicWords PronicCentralWords PronicSuffixStability

def returnPrefix (q : ℤ) (m ell : ℕ) : List ℤ :=
  B q m ++ List.replicate ell (-b q) ++ [-(b q-1),-h q,-q]
    ++ List.replicate (m-ell-3) (h q)
def RWord (q : ℤ) (m ell : ℕ) (k : ℤ) : List ℤ := returnPrefix q m ell ++ [h q-k]
def translate (k : ℝ) (s : ℝ×ℝ) : ℝ×ℝ := (s.1+k,s.2+k)

private theorem last_digit (q : ℤ) (m ell : ℕ) (hm : ell+3≤m) :
    RBase q m ell=returnPrefix q m ell ++ [h q] := by
  have he : m-ell-2=(m-ell-3)+1 := by omega
  simp only [RBase,returnPrefix,he,List.replicate_add,List.replicate_one,List.append_assoc]

theorem actual_translation (q : ℤ) (x : ℝ) (m ell : ℕ) (k : ℤ) (hm : ell+3≤m) :
    run x (1,1) (RWord q m ell k)=translate (k:ℝ) (run x (1,1) (RBase q m ell)) := by
  rw [last_digit q m ell hm]
  simp only [RWord,run_append,run,step,translate,Int.cast_sub]
  congr 1 <;> ring

theorem RWord_admissible {q k : ℤ} (hq : 3≤q) (hk0 : 0≤k) (hk1 : k≤h q) (m ell : ℕ) :
    ∀d∈RWord q m ell k,|d|≤h q := by
  have hh : 0≤h q := by dsimp [h]; nlinarith
  have hb : 0≤b q := by dsimp [b]; nlinarith
  have hb1 : b q≤h q := by dsimp [b,h]; nlinarith
  have hb2 : 1≤b q := by dsimp [b]; nlinarith
  have hqH : q≤h q := by dsimp [h]; nlinarith
  intro d hd
  simp only [RWord,returnPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hd
  rcases hd with (((hd|⟨_,rfl⟩)|(rfl|rfl|rfl))|⟨_,rfl⟩)|rfl
  · exact B_admissible hq m d hd
  · simpa [abs_neg,abs_of_nonneg hb] using hb1
  · apply abs_le.mpr; constructor <;> omega
  · simpa only [abs_neg,abs_of_nonneg hh] using (le_rfl : h q≤h q)
  · simpa only [abs_neg,abs_of_nonneg (by omega : 0≤q)] using hqH
  · simpa only [abs_of_nonneg hh] using (le_rfl : h q≤h q)
  · apply abs_le.mpr; constructor <;> omega

theorem translate_error {E k : ℝ} {s t : ℝ×ℝ} (he : TraceError E s t) :
    TraceError E (translate k s) (translate k t) := by
  dsimp [TraceError,translate] at *
  convert he using 1 <;> ring

end ArithmeticTopology.PronicTranslatedWords
#print axioms ArithmeticTopology.PronicTranslatedWords.actual_translation
#print axioms ArithmeticTopology.PronicTranslatedWords.RWord_admissible
#print axioms ArithmeticTopology.PronicTranslatedWords.translate_error
