import ArithmeticTopology.AlternatingCrossing
import ArithmeticTopology.CylinderCarriers

/-! Concrete upward access rays convert alternating anchors to a path carrier. -/
noncomputable section
open Set
namespace ArithmeticTopology.AccessRays

private theorem rectangle_connected {p q : ℝ × ℝ} (hpq : p ≤ q) :
    IsConnected (Icc p q) := by
  rw [Icc_prod_eq]
  exact (isConnected_Icc hpq.1).prod (isConnected_Icc hpq.2)

/-- Alternating upward access rays force two compact continua to intersect.
The hypotheses express separation from the four rays by coordinate inequalities. -/
theorem continua_interleave_with_access {K L : Set (ℝ × ℝ)}
    {a₀ a₁ b₀ b₁ : ℝ × ℝ}
    (hKc : IsCompact K) (hLc : IsCompact L) (hK : IsConnected K) (hL : IsConnected L)
    (ha₀ : a₀ ∈ K) (ha₁ : a₁ ∈ K) (hb₀ : b₀ ∈ L) (hb₁ : b₁ ∈ L)
    (h₀ : a₀.1 < b₀.1) (h₁ : b₀.1 < a₁.1) (h₂ : a₁.1 < b₁.1)
    (hAa₀ : ∀ z ∈ L, z.1 = a₀.1 → z.2 < a₀.2)
    (hAa₁ : ∀ z ∈ L, z.1 = a₁.1 → z.2 < a₁.2)
    (hAb₀ : ∀ z ∈ K, z.1 = b₀.1 → z.2 < b₀.2)
    (hAb₁ : ∀ z ∈ K, z.1 = b₁.1 → z.2 < b₁.2) : (K ∩ L).Nonempty := by
  have hcompact := hKc.union hLc
  obtain ⟨A,hA⟩ := hcompact.bddBelow_image continuous_fst.continuousOn
  obtain ⟨B,hB⟩ := hcompact.bddAbove_image continuous_fst.continuousOn
  obtain ⟨C,hC⟩ := hcompact.bddBelow_image continuous_snd.continuousOn
  obtain ⟨T,hT⟩ := hcompact.bddAbove_image continuous_snd.continuousOn
  have hbox {z : ℝ × ℝ} (hz : z ∈ K ∪ L) : z ∈ Icc (A,C) (B,T) :=
    ⟨⟨hA ⟨z,hz,rfl⟩,hC ⟨z,hz,rfl⟩⟩,⟨hB ⟨z,hz,rfl⟩,hT ⟨z,hz,rfl⟩⟩⟩
  have hba₀ := hbox (Or.inl ha₀)
  have hba₁ := hbox (Or.inl ha₁)
  have hbb₀ := hbox (Or.inr hb₀)
  have hbb₁ := hbox (Or.inr hb₁)
  let Va₀ := Icc a₀ (a₀.1,T)
  let Va₁ := Icc a₁ (a₁.1,T)
  let Vb₀ := Icc b₀ (b₀.1,T)
  let Vb₁ := Icc b₁ (b₁.1,T)
  have hle {z : ℝ × ℝ} (hz : z ∈ Icc (A,C) (B,T)) : z ≤ (z.1,T) :=
    ⟨le_rfl,hz.2.2⟩
  have hmem {z : ℝ × ℝ} (hz : z ∈ Icc (A,C) (B,T)) :
      z ∈ Icc z (z.1,T) := ⟨le_rfl,hle hz⟩
  have htop {z : ℝ × ℝ} (hz : z ∈ Icc (A,C) (B,T)) :
      (z.1,T) ∈ Icc z (z.1,T) := ⟨hle hz,le_rfl⟩
  have hsub {z : ℝ × ℝ} (hz : z ∈ Icc (A,C) (B,T)) :
      Icc z (z.1,T) ⊆ Icc (A,C) (B,T) := by
    intro v hv
    exact ⟨hz.1.trans hv.1,⟨hv.2.1.trans hz.2.1,hv.2.2⟩⟩
  let Kbig := K ∪ (Va₀ ∪ Va₁)
  let Lbig := L ∪ (Vb₀ ∪ Vb₁)
  have hKbig : IsConnected Kbig := by
    have h0 := IsConnected.union ⟨a₀,ha₀,hmem hba₀⟩ hK (rectangle_connected (hle hba₀))
    have h1 := IsConnected.union ⟨a₁,Or.inl ha₁,hmem hba₁⟩ h0 (rectangle_connected (hle hba₁))
    simpa only [Kbig,Va₀,Va₁,union_assoc] using h1
  have hLbig : IsConnected Lbig := by
    have h0 := IsConnected.union ⟨b₀,hb₀,hmem hbb₀⟩ hL (rectangle_connected (hle hbb₀))
    have h1 := IsConnected.union ⟨b₁,Or.inl hb₁,hmem hbb₁⟩ h0 (rectangle_connected (hle hbb₁))
    simpa only [Lbig,Vb₀,Vb₁,union_assoc] using h1
  have hKbox : Kbig ⊆ Icc (A,C) (B,T) := by
    intro z hz
    rcases hz with hz | hz | hz
    · exact hbox (Or.inl hz)
    · exact hsub hba₀ hz
    · exact hsub hba₁ hz
  have hLbox : Lbig ⊆ Icc (A,C) (B,T) := by
    intro z hz
    rcases hz with hz | hz | hz
    · exact hbox (Or.inr hz)
    · exact hsub hbb₀ hz
    · exact hsub hbb₁ hz
  obtain ⟨z,hzK,hzL⟩ := AlternatingCrossing.continua_interleave_on_top
    (hKc.union (isCompact_Icc.union isCompact_Icc))
    (hLc.union (isCompact_Icc.union isCompact_Icc)) hKbig hLbig hKbox hLbox
    (Or.inr (Or.inl (htop hba₀))) (Or.inr (Or.inr (htop hba₁)))
    (Or.inr (Or.inl (htop hbb₀))) (Or.inr (Or.inr (htop hbb₁))) h₀ h₁ h₂
  have hray {v : ℝ × ℝ} (hv : z ∈ Icc v (v.1,T)) : z.1 = v.1 ∧ v.2 ≤ z.2 :=
    ⟨le_antisymm hv.2.1 hv.1.1,hv.1.2⟩
  have hnotray (v : ℝ × ℝ) (hv : ∀ z ∈ L, z.1=v.1 → z.2<v.2)
      (hne₀ : v.1 ≠ b₀.1) (hne₁ : v.1 ≠ b₁.1)
      (hz : z ∈ Icc v (v.1,T)) : False := by
    have hvz := hray hz
    rcases hzL with hzL | hzL | hzL
    · exact (not_lt_of_ge hvz.2) (hv z hzL hvz.1)
    · exact hne₀ (hvz.1.symm.trans (hray hzL).1)
    · exact hne₁ (hvz.1.symm.trans (hray hzL).1)
  have hzK' : z ∈ K := by
    rcases hzK with hzK | hzK | hzK
    · exact hzK
    · exact (hnotray a₀ hAa₀ (ne_of_lt h₀) (ne_of_lt (h₀.trans (h₁.trans h₂))) hzK).elim
    · exact (hnotray a₁ hAa₁ (ne_of_gt h₁) (ne_of_lt h₂) hzK).elim
  have hzL' : z ∈ L := by
    rcases hzL with hzL | hzL | hzL
    · exact hzL
    · exact ((not_lt_of_ge (hray hzL).2) (hAb₀ z hzK' (hray hzL).1)).elim
    · exact ((not_lt_of_ge (hray hzL).2) (hAb₁ z hzK' (hray hzL).1)).elim
  exact ⟨z,hzK',hzL'⟩

/-- Four separated upward access rays give an actual complex path carrier. -/
theorem crossingCarrier_of_upward_access {D : Set ℂ} {a₀ a₁ b₀ b₁ v : ℂ}
    (h₀ : a₀.re < (b₀+v).re) (h₁ : (b₀+v).re < a₁.re) (h₂ : a₁.re < (b₁+v).re)
    (hAa₀ : ∀ z ∈ D, (z+v).re = a₀.re → (z+v).im < a₀.im)
    (hAa₁ : ∀ z ∈ D, (z+v).re = a₁.re → (z+v).im < a₁.im)
    (hAb₀ : ∀ z ∈ D, z.re = (b₀+v).re → z.im < (b₀+v).im)
    (hAb₁ : ∀ z ∈ D, z.re = (b₁+v).re → z.im < (b₁+v).im) :
    CylinderCarriers.CrossingCarrier D a₀ a₁ b₀ b₁ v := by
  intro p q hp hq
  let P : PlanarCrossing.Interval → ℝ × ℝ := fun t => ((p t).re,(p t).im)
  let Q : PlanarCrossing.Interval → ℝ × ℝ := fun t => ((q t+v).re,(q t+v).im)
  have hP : Continuous P := (Complex.continuous_re.comp p.continuous).prodMk
    (Complex.continuous_im.comp p.continuous)
  have hQ : Continuous Q := (Complex.continuous_re.comp (q.continuous.add continuous_const)).prodMk
    (Complex.continuous_im.comp (q.continuous.add continuous_const))
  have hP0 : P 0 = (a₀.re,a₀.im) := by simp [P]
  have hP1 : P 1 = (a₁.re,a₁.im) := by simp [P]
  have hQ0 : Q 0 = ((b₀+v).re,(b₀+v).im) := by simp [Q]
  have hQ1 : Q 1 = ((b₁+v).re,(b₁+v).im) := by simp [Q]
  obtain ⟨z,⟨s,hs⟩,⟨t,ht⟩⟩ := continua_interleave_with_access
    (isCompact_range hP) (isCompact_range hQ) (isConnected_range hP) (isConnected_range hQ)
    ⟨0,hP0⟩ ⟨1,hP1⟩ ⟨0,hQ0⟩ ⟨1,hQ1⟩ h₀ h₁ h₂
    (fun z ⟨t,ht⟩ he => by subst z; exact hAa₀ _ (hq t) he)
    (fun z ⟨t,ht⟩ he => by subst z; exact hAa₁ _ (hq t) he)
    (fun z ⟨t,ht⟩ he => by subst z; exact hAb₀ _ (hp t) he)
    (fun z ⟨t,ht⟩ he => by subst z; exact hAb₁ _ (hp t) he)
  have he := hs.trans ht.symm
  exact ⟨s,t,Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

end ArithmeticTopology.AccessRays
#print axioms ArithmeticTopology.AccessRays.continua_interleave_with_access
#print axioms ArithmeticTopology.AccessRays.crossingCarrier_of_upward_access
