import ArithmeticTopology.SupportCoordinateBounds

/-! Actual-core soundness of a norm-sensitive value bound and polynomial
support bound. Strict finite exits also exclude real contacts by closure. -/

noncomputable section
open Set
namespace ArithmeticTopology.NormPrefixExclusion
open FinitePrefixExclusion SupportCoordinateBounds

def Exit (h : ℕ) (c : ℂ) (s : ℝ × ℝ) : Prop :=
  (h : ℝ) < |s.2| * (‖c‖-1)^2 ∨
  (h : ℝ)*((c.re-1)^2+1) < |s.1| * (c.re-1)^2

def Escapes (h : ℕ) (c : ℂ) : ℕ → (ℝ × ℝ) → Prop
  | 0, s => Exit h c s
  | N+1, s => Exit h c s ∨ ∀ d : Digit h, Escapes h c N (step c d.val s)

/-- Actual marked digit tails satisfy all finite prefix support tests. -/
theorem not_escapes_tail {h : ℕ} {c : ℂ} (hx : 1 < c.re) (hi : c.im ≠ 0)
    (N : ℕ) (a : Address h) : ¬ Escapes h c N (state c (tailValue c a)) := by
  have hno (a : Address h) : ¬ Exit h c (state c (tailValue c a)) := by
    have hc : 1 < ‖c‖ := hx.trans_le (Complex.re_le_norm c)
    have hv := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hc))).mp (state_v_bound hc hi a)
    have hs := (state_coarse_bounds hx hi a).2
    rintro (he | he)
    · exact not_lt_of_ge hv he
    · exact not_lt_of_ge hs he
  induction N generalizing a with
  | zero => exact hno a
  | succ N ih =>
    rintro (he | he)
    · exact hno a he
    · have ht := he (a 0)
      have hc : 1 < ‖c‖ := hx.trans_le (Complex.re_le_norm c)
      have hn : state c (tailValue c (fun n => a (n+1))) = step c (a 0).val (state c (tailValue c a)) := by
        rw [tailValue_next hc a,state_next c (tailValue c a) (a 0).val hi]
      rw [← hn] at ht
      exact ih (fun n => a (n+1)) ht

/-- The actual nonreal root closure has a genuine admissible prefix at every
depth; this is not assumed as a geometric input. -/
theorem not_escapes_nonreal_root {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hx : 1 < c.re) (hi : c.im ≠ 0) (hr : c ∈ rootClosure (h : ℤ)) (N : ℕ) :
    ¬ Escapes h c N (2*c.re,1) := by
  have hc : 1 < ‖c‖ := hx.trans_le (Complex.re_le_norm c)
  obtain ⟨d,hd,hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hc).mp hr
  let a : Address h := fun n => ⟨d n,abs_le.mp (hd n)⟩
  have ha : seriesValue c a = 1 := hs.tsum_eq
  have ht : tailValue c a = c := by rw [tailValue_eq_mul_seriesValue hc a,ha,mul_one]
  simpa [ht,state_initial c hi] using not_escapes_tail hx hi N a

theorem isOpen_exit (h : ℕ) : IsOpen {p : ℂ × (ℝ × ℝ) | Exit h p.1 p.2} := by
  have hH : Continuous (fun p : ℂ × (ℝ × ℝ) => (p.1.re-1)^2) :=
    ((Complex.continuous_re.comp continuous_fst).sub continuous_const).pow 2
  have hR : Continuous (fun p : ℂ × (ℝ × ℝ) => (‖p.1‖-1)^2) :=
    (((continuous_norm.comp continuous_fst).sub continuous_const).pow 2)
  have hS : Continuous (fun p : ℂ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
  have hV : Continuous (fun p : ℂ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_const (hV.abs.mul hR)).union
    (isOpen_lt (continuous_const.mul (hH.add continuous_const)) (hS.abs.mul hH))

private theorem continuous_parameter_step (d : ℤ) :
    Continuous (fun p : ℂ × (ℝ × ℝ) => (p.1,step p.1 d p.2)) := by
  have hx : Continuous (fun p : ℂ × (ℝ × ℝ) => p.1.re) := Complex.continuous_re.comp continuous_fst
  have hy : Continuous (fun p : ℂ × (ℝ × ℝ) => p.1.im) := Complex.continuous_im.comp continuous_fst
  have hR : Continuous (fun p : ℂ × (ℝ × ℝ) => (‖p.1‖-1)^2) :=
    (((continuous_norm.comp continuous_fst).sub continuous_const).pow 2)
  have hS : Continuous (fun p : ℂ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
  have hV : Continuous (fun p : ℂ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
  exact continuous_fst.prodMk
    ((((continuous_const.mul hx).mul (hS.sub continuous_const)).sub
      (((hx.pow 2).add (hy.pow 2)).mul hV)).prodMk (hS.sub continuous_const))

/-- All strict finite support exits persist under parameter perturbation. -/
theorem isOpen_escapes (h : ℕ) (N : ℕ) :
    IsOpen {p : ℂ × (ℝ × ℝ) | Escapes h p.1 N p.2} := by
  induction N with
  | zero => exact isOpen_exit h
  | succ N ih =>
    have hd (d : Digit h) : IsOpen {p : ℂ × (ℝ × ℝ) | Escapes h p.1 N (step p.1 d.val p.2)} :=
      ih.preimage (continuous_parameter_step d.val)
    convert (isOpen_exit h).union (isOpen_iInter_of_finite hd) using 1
    ext p
    simp only [Escapes,Set.mem_union,Set.mem_setOf_eq,Set.mem_iInter]

def region (h : ℕ) (N : ℕ) : Set ℂ := {c | 1 < c.re ∧ Escapes h c N (2*c.re,1)}

theorem region_isOpen (h : ℕ) (N : ℕ) : IsOpen (region h N) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_escapes h N).preimage
      (continuous_id.prodMk ((continuous_const.mul Complex.continuous_re).prodMk continuous_const)))

/-- The open finite-prefix test excludes the actual core at nonreal parameters
and at every real contact. No real membership test or density hypothesis is used. -/
theorem escapes_not_mem_core {h : ℕ} (hh : 1 ≤ h) {c : ℂ} (hx : 1 < c.re) {N : ℕ}
    (he : Escapes h c N (2*c.re,1)) : c ∉ coreClosure (h : ℤ) := by
  have hsub : nonrealRootSet (h : ℤ) ⊆ (region h N)ᶜ := by
    intro z hz hzU
    exact not_escapes_nonreal_root hh hzU.1 hz.2 (subset_closure hz.1) N hzU.2
  have hcl : coreClosure (h : ℤ) ⊆ (region h N)ᶜ :=
    closure_minimal hsub (region_isOpen h N).isClosed_compl
  intro hc
  exact hcl hc ⟨hx,he⟩

end ArithmeticTopology.NormPrefixExclusion

#print axioms ArithmeticTopology.NormPrefixExclusion.not_escapes_nonreal_root
#print axioms ArithmeticTopology.NormPrefixExclusion.escapes_not_mem_core

#print axioms ArithmeticTopology.NormPrefixExclusion.not_escapes_tail
#print axioms ArithmeticTopology.NormPrefixExclusion.isOpen_exit
#print axioms ArithmeticTopology.NormPrefixExclusion.isOpen_escapes
#print axioms ArithmeticTopology.NormPrefixExclusion.region_isOpen
