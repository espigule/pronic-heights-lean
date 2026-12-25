import ArithmeticTopology.ShiftedPrefix

/-!
# Shifted prefixes as actual consecutive-piece cylinder translations

This module ties the analytic prefix equations to the unchanged finite IFS
alphabet. Both address prefixes have the same positive length, and their first
digits are consecutive. The factor minus two is explicit throughout.
-/

noncomputable section
open Filter Set Metric Polynomial Finset
open scoped Topology

namespace ArithmeticTopology.PrefixAddresses
open ActualAttractor

/-- Value of an actual finite alphabet address prefix. -/
def prefixValue (h : ℕ) (a : Address h) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, (digit h (a k) : ℂ) * z^k

/-- Translation between two actual equal-length cylinders in exterior coordinates. -/
def addressTranslation (h : ℕ) (a b : Address h) (m : ℕ) (c : ℂ) : ℂ :=
  c^m * (prefixValue h a m c⁻¹ - prefixValue h b m c⁻¹)

/-- Every bounded integer sequence is realized by differences of actual address
prefixes beginning in the first two pieces, at every length and parameter. -/
theorem exists_consecutive_prefix_addresses {h : ℕ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ k, |d k| ≤ (h : ℤ)) :
    ∃ a b : Address h, a 0 = 0 ∧ b 0 = ⟨1, by omega⟩ ∧
      ∀ N : ℕ, ∀ z : ℂ,
        prefixValue h a (N+1) z - prefixValue h b (N+1) z =
          -2 * (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z := by
  let pos (k : ℕ) : Fin (h+1) :=
    ⟨(d k).toNat, by have hb := Int.toNat_le.mpr (abs_le.mp (hd k)).2; omega⟩
  let neg (k : ℕ) : Fin (h+1) :=
    ⟨(-d k).toNat, by
      have hi : -d k ≤ (h : ℤ) := by have hb := (abs_le.mp (hd k)).1; omega
      have hb := Int.toNat_le.mpr hi
      omega⟩
  let a : Address h := fun k => Nat.casesOn k 0 pos
  let b : Address h := fun k => Nat.casesOn k ⟨1, by omega⟩ neg
  have htail (k : ℕ) : (digit h (a (k+1)) : ℂ) - digit h (b (k+1)) =
      2 * (d k : ℂ) := by
    have he := Int.toNat_sub_toNat_neg (d k)
    have heC : ((d k).toNat : ℂ) - ((-d k).toNat : ℂ) = (d k : ℂ) := by
      exact_mod_cast he
    simp only [a, b, Nat.casesOn, pos, neg, digit, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    linear_combination 2 * heC
  refine ⟨a, b, rfl, rfl, ?_⟩
  intro N z
  induction N with
  | zero =>
    simp [prefixValue, a, b, digit, RootSeries.truncation_eval]
    ring
  | succ N ih =>
    have ha : prefixValue h a (N+1+1) z =
        prefixValue h a (N+1) z + (digit h (a (N+1)) : ℂ) * z^(N+1) := by
      exact sum_range_succ _ _
    have hb : prefixValue h b (N+1+1) z =
        prefixValue h b (N+1) z + (digit h (b (N+1)) : ℂ) * z^(N+1) := by
      exact sum_range_succ _ _
    have hp := RootSeries.truncation_eval d N z
    have hp' := RootSeries.truncation_eval d (N+1) z
    rw [sum_range_succ] at hp'
    have hdigit := htail N
    rw [ha, hb]
    linear_combination ih + z^(N+1) * hdigit + 2 * hp' - 2 * hp

/-- The arbitrarily close prescribed translations obtained analytically are
translations of actual positive-length cylinders in consecutive first pieces.
There is no carrier, interiority, or regularity hypothesis in this realization. -/
theorem exterior_zero_mem_closure_actual_translations {h : ℕ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ k, |d k| ≤ (h : ℤ))
    {c : ℂ} (hc : 1 < ‖c‖)
    (hzero : RootSeries.integerDigitFunction d c⁻¹ = 0)
    (w : ℂ) (M : ℕ) :
    ∃ a b : Address h, a 0 = 0 ∧ b 0 = ⟨1, by omega⟩ ∧
      c ∈ closure {y : ℂ | ∃ N : ℕ, M ≤ N ∧ addressTranslation h a b (N+1) y = w} := by
  obtain ⟨a, b, ha, hb, hp⟩ := exists_consecutive_prefix_addresses hh d hd
  refine ⟨a, b, ha, hb, ?_⟩
  have hm := ShiftedPrefix.exterior_zero_mem_closure_prefix_translations
    (show (0 : ℤ) ≤ h by omega) d hd (-w / 2) M hc hzero
  apply closure_mono _ hm
  rintro y ⟨N, hN, he⟩
  refine ⟨N, hN, ?_⟩
  rw [addressTranslation, hp]
  calc
    _ = -2 * ShiftedPrefix.prefixTranslation d N y := by
      unfold ShiftedPrefix.prefixTranslation
      ring
    _ = w := by rw [he]; ring

end ArithmeticTopology.PrefixAddresses

#print axioms ArithmeticTopology.PrefixAddresses.exists_consecutive_prefix_addresses
#print axioms ArithmeticTopology.PrefixAddresses.exterior_zero_mem_closure_actual_translations
