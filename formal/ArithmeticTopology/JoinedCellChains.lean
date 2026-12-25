import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.JoinedCellChains
open PronicFixedCells StrictCellChains

/-- Concatenate finite linked cell chains at a shared endpoint cell. -/
theorem cover {q T : ℝ} (left right : ℕ→Cell) {K N : ℕ} (hK : 0<K) (hN : 0<N)
    (hjoin : left (K-1)=right 0)
    (hfirst : LowerReady q (left 0) T) (hlast : UpperReady q (right N) T)
    (hleft : ∀i,i+1<K→Linked q (left i) (left (i+1)))
    (hright : ∀i<N,Linked q (right i) (right (i+1))) :
    (∃i<K,Inside q (left i) T) ∨ (∃i≤N,Inside q (right i) T) := by
  let path : ℕ→Cell := fun i=>if i<K then left i else right (i+1-K)
  have hf : LowerReady q (path 0) T := by simpa [path,hK] using hfirst
  have he : path (K+N-1)=right N := by
    dsimp [path]
    rw [if_neg (by omega),show K+N-1+1-K=N by omega]
  have hh : ∀i<K+N-1,Linked q (path i) (path (i+1)) := by
    intro i hi
    by_cases hl : i+1<K
    · simpa [path,hl,show i<K by omega] using hleft i hl
    · by_cases heq : i+1=K
      · have ei : i=K-1 := by omega
        have en : i+1+1-K=1 := by omega
        dsimp only [path]
        rw [if_pos (show i<K by omega),if_neg hl,en,ei,hjoin]
        simpa using hright 0 hN
      · have hki : ¬i<K := by omega
        have hn : i+1-K<N := by omega
        have ei : i+1+1-K=(i+1-K)+1 := by omega
        simpa only [path,if_neg hki,if_neg hl,ei] using hright (i+1-K) hn
  have ht : UpperReady q (path (K+N-1)) T := he ▸ hlast
  obtain ⟨i,hi,hc⟩ := StrictCellChains.cover path (K+N-1) hf ht hh
  by_cases hik : i<K
  · exact Or.inl ⟨i,hik,by simpa [path,hik] using hc⟩
  · exact Or.inr ⟨i+1-K,by omega,by simpa [path,hik] using hc⟩

end ArithmeticTopology.JoinedCellChains
#print axioms ArithmeticTopology.JoinedCellChains.cover
