import ArithmeticTopology.HeightSixGridSet

/-! Exact integer endpoint inequalities imply buffered image inclusion for
all points of a grid source rectangle and the entire parameter interval. -/
set_option maxHeartbeats 800000
noncomputable section
namespace ArithmeticTopology.HeightSixGridMap
open HeightSixGridGeometry HeightSixGridSet HeightSixJetPerturbation

/-- The eight scalar checks are linear integer inequalities. Their order
and signs match the historical rational rectangle-union checker. -/
def ImageBounds (a b Q N m : ℤ) (r : Row) (d PL PH VL VH : ℤ) : Prop :=
  PL*Q ≤ a*r.col-d*N*Q-m*Q ∧ PL*Q ≤ b*r.col-d*N*Q-m*Q ∧
  a*(r.col+1)-d*N*Q+m*Q ≤ (PH+1)*Q ∧
  b*(r.col+1)-d*N*Q+m*Q ≤ (PH+1)*Q ∧
  VL*Q ≤ a*(r.col+r.lo)-d*N*Q-m*Q ∧
  VL*Q ≤ b*(r.col+r.lo)-d*N*Q-m*Q ∧
  a*(r.col+r.hi+2)-d*N*Q+m*Q ≤ (VH+1)*Q ∧
  b*(r.col+r.hi+2)-d*N*Q+m*Q ≤ (VH+1)*Q

private theorem scaled_close {Q N m : ℤ} (hQ : 0 < Q) (hN : 0 < N)
    {t z : ℝ} (hc : |t-z| ≤ (m : ℝ)/N) :
    |(Q : ℝ)*N*t-(Q : ℝ)*N*z| ≤ (m : ℝ)*Q := by
  have hQr : (0 : ℝ)<Q := by exact_mod_cast hQ
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  have h := (le_div_iff₀ hNr).mp hc
  have hm := mul_le_mul_of_nonneg_left h hQr.le
  rw [show (Q : ℝ)*N*t-(Q : ℝ)*N*z=(Q : ℝ)*N*(t-z) by ring,
    abs_mul,abs_of_pos (mul_pos hQr hNr)]
  nlinarith

/-- Source identity, parameter endpoints, and the closed square buffer are
bound to the actual real digit map, not to an unconnected affine enclosure. -/
theorem image_bounds_sound {a b Q N m : ℤ} (hQ : 0 < Q) (hN : 0 < N)
    {x : ℝ} (hx : 0 ≤ x) (ha : (a : ℝ) ≤ x*Q) (hb : x*Q ≤ b)
    (r : Row) (d PL PH VL VH : ℤ)
    (hbounds : ImageBounds a b Q N m r d PL PH VL VH)
    (s : ℝ × ℝ) (hs : s ∈ rowSet (N : ℝ) r)
    (t : ℝ × ℝ)
    (hc : close ((m : ℝ)/N) t (InvariantOrbits.realStep x (d : ℝ) s)) :
    (PL : ℝ) ≤ (N : ℝ)*t.1 ∧ (N : ℝ)*t.1 ≤ (PH : ℝ)+1 ∧
    (VL : ℝ) ≤ (N : ℝ)*t.2 ∧ (N : ℝ)*t.2 ≤ (VH : ℝ)+1 := by
  have hQr : (0 : ℝ)<Q := by exact_mod_cast hQ
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  rcases hs with ⟨⟨hpL,hvL⟩,⟨hpR,hvR⟩⟩
  have hsp : (r.col : ℝ) ≤ (N : ℝ)*s.1 ∧ (N : ℝ)*s.1 ≤ (r.col : ℝ)+1 := by
    have h1 := (div_le_iff₀ hNr).mp hpL
    have h2 := (le_div_iff₀ hNr).mp hpR
    constructor <;> nlinarith
  have hsv : (r.lo : ℝ) ≤ (N : ℝ)*s.2 ∧ (N : ℝ)*s.2 ≤ (r.hi : ℝ)+1 := by
    have h1 := (div_le_iff₀ hNr).mp hvL
    have h2 := (le_div_iff₀ hNr).mp hvR
    constructor <;> nlinarith
  have hp := scaled_close hQ hN hc.1
  have hv := scaled_close hQ hN hc.2
  have ep : (Q : ℝ)*N*(InvariantOrbits.realStep x (d : ℝ) s).1 =
      (x*(Q : ℝ))*((N : ℝ)*s.1)-(d : ℝ)*N*Q := by
    dsimp [InvariantOrbits.realStep]
    ring
  have ev : (Q : ℝ)*N*(InvariantOrbits.realStep x (d : ℝ) s).2 =
      (x*(Q : ℝ))*((N : ℝ)*s.1+(N : ℝ)*s.2)-(d : ℝ)*N*Q := by
    dsimp [InvariantOrbits.realStep]
    ring
  rw [ep] at hp
  rw [ev] at hv
  rcases hbounds with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  have hbL : (PL : ℝ)*Q ≤ (a : ℝ)*r.col-(d : ℝ)*N*Q-(m : ℝ)*Q ∧
      (PL : ℝ)*Q ≤ (b : ℝ)*r.col-(d : ℝ)*N*Q-(m : ℝ)*Q := by
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hbR : (a : ℝ)*((r.col : ℝ)+1)-(d : ℝ)*N*Q+(m : ℝ)*Q ≤ ((PH : ℝ)+1)*Q ∧
      (b : ℝ)*((r.col : ℝ)+1)-(d : ℝ)*N*Q+(m : ℝ)*Q ≤ ((PH : ℝ)+1)*Q := by
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hbV : (VL : ℝ)*Q ≤ (a : ℝ)*((r.col : ℝ)+r.lo)-(d : ℝ)*N*Q-(m : ℝ)*Q ∧
      (VL : ℝ)*Q ≤ (b : ℝ)*((r.col : ℝ)+r.lo)-(d : ℝ)*N*Q-(m : ℝ)*Q := by
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  have hbW : (a : ℝ)*((r.col : ℝ)+r.hi+2)-(d : ℝ)*N*Q+(m : ℝ)*Q ≤ ((VH : ℝ)+1)*Q ∧
      (b : ℝ)*((r.col : ℝ)+r.hi+2)-(d : ℝ)*N*Q+(m : ℝ)*Q ≤ ((VH : ℝ)+1)*Q := by
    exact ⟨by exact_mod_cast h7, by exact_mod_cast h8⟩
  obtain ⟨hpL',hpR',hvL',hvR'⟩ := buffered_image_box ha hb
    (mul_nonneg hx hQr.le) hsp hsv hp hv hbL hbR hbV hbW
  constructor
  · apply (mul_le_mul_right hQr).mp
    convert hpL' using 1
    ring
  constructor
  · apply (mul_le_mul_right hQr).mp
    convert hpR' using 1
    ring
  constructor
  · apply (mul_le_mul_right hQr).mp
    convert hvL' using 1
    ring
  · apply (mul_le_mul_right hQr).mp
    convert hvR' using 1
    ring

end ArithmeticTopology.HeightSixGridMap
#print axioms ArithmeticTopology.HeightSixGridMap.image_bounds_sound
