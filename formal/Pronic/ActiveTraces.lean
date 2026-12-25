import Pronic.RealTraces
import ArithmeticTopology.DoubleZeroPersistence

/-!
# Active double zeros at the heights `h ≥ 5`

`theoremD_active`: for every nonpronic `h ≥ 5`, the active set `𝒜_h`, that is, the set of real points of
the core `𝒞_h` in `(0,1)`, and its complement in `(0,1)` have infinitely many connected components.

By `Ref.exists_double`, the double zeros `x ≠ t` that `Pronic/RealTraces.lean` finds next to the double
zero `t` of a live reference belong to series with infinitely many digits less than `h` and infinitely
many digits larger than `-h`. Such a series can be changed by `± z^N` for infinitely many `N`, and one of
the two signs splits `x` into nonreal zeros (`Flexible.mem_A`). So the relatively clopen pieces of `𝒟_h`
used there contain points of `𝒜_h`.

The analytic step, that a small perturbation `± z^N` of one of the signs has nonreal zeros near a multiple
zero, is `ArithmeticTopology.NonrealPerturbation.exists_sign_eventually_nonreal_zeros`. The files
`ArithmeticTopology/*` use the same sets under other names; `A_eq` and `D_eq` say so.
-/

open Filter Topology Set

namespace Pronic

theorem A_eq (h : ℕ) : Spec.A h = ArithmeticTopology.DoubleZeroPersistence.activeParameters h := rfl

/-- The series with digits `a` is the series of `ArithmeticTopology` with digits `-a`. -/
theorem series_eq_digits (a : ℕ → ℤ) :
    Spec.series a = ArithmeticTopology.RootSeries.integerDigitFunction (fun k => -a k) := by
  funext w
  simp only [Spec.series, ArithmeticTopology.RootSeries.integerDigitFunction, Int.cast_neg, neg_mul,
    tsum_neg, sub_neg_eq_add]

theorem D_eq (h : ℕ) :
    Spec.D h = ArithmeticTopology.DoubleZeroPersistence.doubleZeroParameters h := by
  ext t
  constructor
  · rintro ⟨h0, h1, a, ha, hf, hd⟩
    refine ⟨h0, h1, fun k => -a k, fun k => ?_, ?_, ?_⟩
    · rw [abs_neg]; exact ha k
    · rw [← series_eq_digits]; exact hf
    · rw [← series_eq_digits]; exact hd
  · rintro ⟨h0, h1, d, hd, hf, hder⟩
    have hs : Spec.series (fun k => -d k) = ArithmeticTopology.RootSeries.integerDigitFunction d := by
      rw [series_eq_digits]; simp only [neg_neg]
    refine ⟨h0, h1, fun k => -d k, fun k => ?_, ?_, ?_⟩
    · rw [abs_neg]; exact hd k
    · rw [hs]; exact hf
    · rw [hs]; exact hder

/-- **Lemma 2.6**, first statement: a real limit of nonreal roots is a double zero. -/
theorem A_subset_D {h : ℕ} (hh : 1 ≤ h) : Spec.A h ⊆ Spec.D h := by
  rw [D_eq]
  exact ArithmeticTopology.DoubleZeroPersistence.active_subset_double_zero hh

namespace Cascade

variable {t : ℝ} {H : ℕ}

open ArithmeticTopology in
/-- An inactive real double zero forces every one of its series to end with a constant digit `h` or
`-h`. -/
theorem inactive_tail {h : ℤ} (hh : 1 ≤ h) {d : ℕ → ℤ} (hd : ∀ n, |d n| ≤ h) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hz : RootSeries.integerDigitFunction d (r : ℂ) = 0)
    (hder : HasDerivAt (RootSeries.integerDigitFunction d) 0 (r : ℂ))
    (hinactive : (r : ℂ) ∉ coreClosure h) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ N, ∀ n, N ≤ n → d n = σ * h := by
  obtain ⟨ε, hε, hpert⟩ := NonrealPerturbation.exists_sign_eventually_nonreal_zeros
    (RootSeries.integerDigitFunction_differentiableOn d hd)
    (by simp [RootSeries.integerDigitFunction_zero]) hr0 hr1 hz hder
  have hcompl : (coreClosure h)ᶜ ∈ 𝓝 (r : ℂ) :=
    (show IsClosed (coreClosure h) from isClosed_closure).isOpen_compl.mem_nhds hinactive
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcompl
  have hblocked : ∀ᶠ N in atTop, ¬ |d (N - 1) + -ε| ≤ h := by
    filter_upwards [hpert δ hδ, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro hadm
    obtain ⟨z, hzn, hzi, hzd, hzero⟩ := hN
    have hF : RootSeries.integerDigitFunction (Function.update d (N - 1) (d (N - 1) + -ε)) z = 0 := by
      rw [PerturbationScaling.integer_digit_function_update hd (N - 1) (-ε) hzn,
        show N - 1 + 1 = N by omega]
      simpa only [Int.cast_neg, neg_mul, sub_neg_eq_add] using hzero
    exact hball hzd (GeometricInputs.nonreal_rootClosure_mem_core
      (RootSeries.bounded_integer_series_zero_mem_rootClosure hh _
        (PerturbationScaling.update_digit_bound hd (N - 1) hadm) hzn hF) hzi)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hblocked
  have hsign : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨-ε, hsign, N, fun n hn => ?_⟩
  exact CountableObstruction.blocked_unit_perturbation (hd n) hsign
    (by simpa only [Nat.add_sub_cancel] using hN (n + 1) (by omega))

/-- A multiple zero in `(0,1)` of an admissible series with infinitely many digits less than `h` and
infinitely many digits larger than `-h` is active: it is a limit of nonreal roots. -/
theorem Flexible.mem_A (hH : 1 ≤ H) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hx : Flexible H x) :
    x ∈ Spec.A H := by
  obtain ⟨f, hfB, hf0, hQ, hlt, hgt⟩ := hx
  by_contra hA
  have hcore : (x : ℂ) ∉ ArithmeticTopology.coreClosure (H : ℤ) := fun h =>
    hA ⟨h0, h1, (ArithmeticTopology.coreClosure_inv_iff (H : ℤ) (x : ℂ)).2 h⟩
  obtain ⟨hz, hder⟩ := (double_iff_Q hfB hf0 h0 h1).2 hQ
  rw [series_eq_digits] at hz hder
  obtain ⟨σ, hσ, N, hN⟩ := inactive_tail (by exact_mod_cast hH)
    (fun n => by rw [abs_neg]; exact hfB (n + 1)) h0 h1 hz hder hcore
  rcases hσ with rfl | rfl
  · obtain ⟨j, hj, hj'⟩ := hgt (N + 1)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := hN i (by omega)
    omega
  · obtain ⟨j, hj, hj'⟩ := hlt (N + 1)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := hN i (by omega)
    omega

/-- The double zero of a live reference is active. -/
theorem LiveAt.mem_A (hH : 1 ≤ H) (hL : LiveAt H t) : t ∈ Spec.A H := by
  obtain ⟨h0, h1⟩ := hL.pos
  have hcl : (t : ℂ) ∈ Spec.C H := by
    have hC : IsClosed (Spec.C H) := isClosed_closure
    rw [← hC.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, L, -, -, -, -, hb, x, hx, -, hxD, -, hxF⟩ := hL.real_pieces hH hε
    obtain ⟨g0, g1, g2⟩ := hxF.mem_A hH hxD.1 hxD.2.1
    refine ⟨x, ?_, ?_⟩
    · have := C_inv g2 (inv_ne_zero (by exact_mod_cast g0.ne'))
      rwa [inv_inv] at this
    · have := hb hx
      rw [Metric.mem_ball, Real.dist_eq] at this
      rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact this
  exact ⟨h0, h1, C_inv hcl (by exact_mod_cast h0.ne')⟩

/-- **Active points next to a live reference.** The components of `𝒜_h` and of its complement in `(0,1)`
accumulate at the double zero of the reference. -/
theorem LiveAt.accumulateA (hH : 1 ≤ H) (hL : LiveAt H t) :
    ComponentsAccumulateR (Spec.A H) t ∧ ComponentsAccumulateR (Ioo 0 1 \ Spec.A H) t := by
  have h1 : SmallComponentsR (Spec.A H) t := smallComponentsR_of_pieces fun ε hε => by
    obtain ⟨K, L, hK, hL, hd, hc, hb, x, hx, hxt, hxD, -, hxF⟩ := hL.real_pieces hH hε
    exact ⟨K, L, hK, hL, hd, ((A_subset_D hH).trans subset_union_left).trans hc, hb, x, hx, hxt,
      hxF.mem_A hH hxD.1 hxD.2.1⟩
  exact ⟨h1.accumulate, (h1.compl hL.pos.1 hL.pos.2 (hL.mem_A hH)).accumulate⟩

/-- **Theorem D(i), the active set.** At every nonpronic height `h ≥ 5` the set `𝒜_h` of real points of
the core in `(0,1)` and its complement in `(0,1)` have infinitely many connected components. -/
theorem theoremD_active {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.ActiveTracesSplit h := by
  obtain ⟨t, ht⟩ := exists_liveAt h5 hp
  obtain ⟨h1, h2⟩ := ht.accumulateA (by omega)
  exact ⟨h1.infinite, h2.infinite⟩

end Cascade

end Pronic
