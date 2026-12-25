import ArithmeticTopology.CompactBandReturns

/-! Infinite legal bounded orbits from the proved terminal rectangle returns. -/
noncomputable section
namespace ArithmeticTopology.CompactBandOrbit
open CentralWords TerminalRenewal TerminalWedge TerminalBounds CompactBandReturns CompactBandPaths

/-- Every point of the terminal rectangle admits an infinite orbit with
actual height-six integer digits, uniformly bounded in both coordinates. -/
theorem rectangle_bounded_orbit {x : ℝ}
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3) (hcone : ConeReturnAt x)
    (s : ℝ × ℝ) (hs : rectangle x s) :
    ∃ states : ℕ → ℝ × ℝ, ∃ digits : ℕ → ℤ,
      states 0 = s ∧ (∀ n, bounded 32658 (states n)) ∧
      (∀ n, -6 ≤ digits n ∧ digits n ≤ 6) ∧
      ∀ n, states (n+1) = step x (states n) (digits n) := by
  have hQB : ∀ t, rectangle x t → bounded 32658 t := by
    intro t ht
    have hb := CompactBandBounds.rectangle_states_bounded hl t ht
    exact ⟨hb.1.trans (by norm_num),hb.2.trans (by norm_num)⟩
  have hreturn : ∀ t, rectangle x t → ∃ d : Digit, ∃ es : List Digit,
      InvariantOrbits.BoundedReturn (fun d : Digit => fun s => step x s d.val)
        (bounded 32658) (rectangle x) (d::es) t := by
    intro t ht
    obtain ⟨ds,hn,hd,hret⟩ := rectangle_bounded_return hl hr hcone t ht
    obtain ⟨es,hlen,htyped⟩ := lift_bounded_return ds t hd hret
    cases es with
    | nil => simp at hlen; omega
    | cons d es => exact ⟨d,es,htyped⟩
  obtain ⟨states,digits,hzero,hbound,hstep⟩ :=
    InvariantOrbits.exists_orbit_of_bounded_returns
      (fun d : Digit => fun s => step x s d.val)
      (bounded 32658) (rectangle x) hQB hreturn s hs
  exact ⟨states,fun n => (digits n).val,hzero,hbound,
    fun n => (digits n).property,hstep⟩

end ArithmeticTopology.CompactBandOrbit
#print axioms ArithmeticTopology.CompactBandOrbit.rectangle_bounded_orbit
