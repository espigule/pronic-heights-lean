import ArithmeticTopology.ParameterPersistence

/-!
# Parameter persistence from nonempty finite-word returns

The return word may depend on the current state and have variable positive
length. A finite family of return words supplies a compact envelope containing
all intermediate states, so the infinite orbit is constructed, not assumed.
-/

noncomputable section
open Set Filter Finset
open scoped Topology

namespace ArithmeticTopology.FiniteWordPersistence

open InvariantOrbits ParameterPersistence

/-- Compactness selects finitely many nonempty words from pointwise strict
finite returns. The same finite family returns every state for all nearby
parameters; neither a common word nor a prescribed return-length bound is assumed. -/
theorem compact_strict_word_return_persists {P S D : Type*}
    [TopologicalSpace P] [TopologicalSpace S]
    (F : P → D → S → S) (K : Set S) (hK : IsCompact K) (p : P)
    (hcont : ∀ ds s, s ∈ K →
      ContinuousAt (fun q : P × S => run (F q.1) ds q.2) (p,s))
    (hreturn : ∀ s ∈ K, ∃ ds : List D, ds ≠ [] ∧
      run (F p) ds s ∈ interior K) :
    ∃ W : Finset (List D), (∀ ds ∈ W, ds ≠ []) ∧
      ∀ᶠ q in 𝓝 p, ∀ s ∈ K, ∃ ds ∈ W, run (F q) ds s ∈ K := by
  classical
  let U : {ds : List D // ds ≠ []} → Set S := fun ds =>
    interior {s | run (F p) ds.val s ∈ interior K}
  have hcover : K ⊆ ⋃ ds, U ds := by
    intro s hs
    obtain ⟨ds, hne, hd⟩ := hreturn s hs
    refine mem_iUnion.mpr ⟨⟨ds,hne⟩, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun t : S => run (F p) ds t) s :=
      (hcont ds s hs).comp (continuousAt_const.prodMk continuousAt_id)
    exact hc.eventually (isOpen_interior.eventually_mem hd)
  obtain ⟨W, hW⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  refine ⟨W.image Subtype.val, ?_, ?_⟩
  · intro ds hds
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hds
    exact w.property
  · apply hK.eventually_forall_of_forall_eventually
    intro s hs
    obtain ⟨ds, hds, hUs⟩ := mem_iUnion₂.mp (hW hs)
    have hd : run (F p) ds.val s ∈ interior K :=
      (interior_subset : U ds ⊆ {t | run (F p) ds.val t ∈ interior K}) hUs
    have hev : ∀ᶠ q : P × S in 𝓝 (p,s),
        run (F q.1) ds.val q.2 ∈ interior K :=
      (hcont ds.val s hs).eventually (isOpen_interior.eventually_mem hd)
    exact hev.mono (fun _ hq => ⟨ds.val, Finset.mem_image.mpr ⟨ds,hds,rfl⟩,
      interior_subset hq⟩)

/-- A compact envelope of every state of one word started in a set. -/
def wordEnvelope {S D : Type*} (F : D → S → S) : List D → Set S → Set S
  | [], K => K
  | d :: ds, K => K ∪ wordEnvelope F ds (F d '' K)

/-- Finitely many continuous digit maps carry compact starting sets through
compact sets at every intermediate step. -/
theorem wordEnvelope_isCompact {S D : Type*} [TopologicalSpace S]
    (F : D → S → S) (hF : ∀ d, Continuous (F d))
    (ds : List D) (K : Set S) (hK : IsCompact K) :
    IsCompact (wordEnvelope F ds K) := by
  induction ds generalizing K with
  | nil => exact hK
  | cons d ds ih => exact hK.union (ih (F d '' K) (hK.image (hF d)))

/-- The envelope includes every intermediate state computed by the actual
digit recurrence. -/
theorem intermediate_mem_wordEnvelope {S D : Type*} (F : D → S → S)
    (ds : List D) (K : Set S) {s : S} (hs : s ∈ K) {t : S}
    (ht : t ∈ intermediateStates F ds s) : t ∈ wordEnvelope F ds K := by
  induction ds generalizing K s with
  | nil => simp only [intermediateStates, List.not_mem_nil] at ht
  | cons d ds ih =>
      rcases List.mem_cons.mp ht with hts | ht
      · exact Or.inl (hts ▸ hs)
      · exact Or.inr (ih (F d '' K) ⟨s, hs, rfl⟩ ht)

/-- A finite family of nonempty return words and a finite entry construct an
infinite orbit in a compact set, including every intermediate state. -/
theorem orbit_from_finite_word_returns {S D : Type*} [TopologicalSpace S]
    (F : D → S → S) (hF : ∀ d, Continuous (F d))
    (K : Set S) (hK : IsCompact K) (W : Finset (List D))
    (hreturn : ∀ s ∈ K, ∃ ds ∈ W, ds ≠ [] ∧ run F ds s ∈ K)
    (s₀ : S) (entry : List D) (hentry : run F entry s₀ ∈ K) :
    ∃ (T : Set S), IsCompact T ∧ ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, states n ∈ T) ∧
      ∀ n, states (n+1) = F (digits n) (states n) := by
  let E : Set S := ⋃ ds ∈ W, wordEnvelope F ds K
  have hE : IsCompact E := W.isCompact_biUnion (fun ds _ =>
    wordEnvelope_isCompact F hF ds K hK)
  let T : Set S := (K ∪ E) ∪ {s | s ∈ intermediateStates F entry s₀}
  have hT : IsCompact T := (hK.union hE).union (List.finite_toSet _).isCompact
  have hKT : ∀ s, s ∈ K → s ∈ T := fun _ hs => Or.inl (Or.inl hs)
  have hret : ∀ s, s ∈ K → ∃ d rest,
      BoundedReturn F (fun s => s ∈ T) (fun s => s ∈ K) (d :: rest) s := by
    intro s hs
    obtain ⟨ds, hds, hne, hend⟩ := hreturn s hs
    have hb : BoundedReturn F (fun s => s ∈ T) (fun s => s ∈ K) ds s := by
      apply (boundedReturn_iff F _ _ ds s).mpr
      refine ⟨?_, hend⟩
      intro t ht
      apply Or.inl ∘ Or.inr
      exact mem_iUnion.mpr ⟨ds, mem_iUnion.mpr ⟨hds,
        intermediate_mem_wordEnvelope F ds K hs ht⟩⟩
    cases ds with
    | nil => exact (hne rfl).elim
    | cons d rest => exact ⟨d, rest, hb⟩
  have hpref : BoundedReturn F (fun s => s ∈ T) (fun s => s ∈ K) entry s₀ := by
    apply (boundedReturn_iff F _ _ entry s₀).mpr
    exact ⟨fun _ ht => Or.inr ht, hentry⟩
  obtain ⟨states, digits, hzero, hstates, hstep⟩ :=
    exists_orbit_of_bounded_entry_and_returns F (fun s => s ∈ T)
      (fun s => s ∈ K) hKT hret s₀ ⟨entry, hpref⟩
  exact ⟨T, hT, states, digits, hzero, hstates, hstep⟩

/-- At a fixed complex parameter the digit step is continuous on the entire
real state space. -/
theorem jetStep_continuous_state (c : ℂ) (d : ℤ) : Continuous (jetStep c d) := by
  unfold jetStep
  fun_prop

/-- The bounded integer alphabet has jointly continuous finite-word dynamics
away from the imaginary parameter axis. -/
theorem bounded_word_joint_continuousAt (c : ℂ) (hre : c.re ≠ 0) (h : ℤ)
    (ds : List {d : ℤ // |d| ≤ h}) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) => run
      (fun d : {d : ℤ // |d| ≤ h} => jetStep q.1 d.val) ds q.2) (c,s) := by
  simp_rw [run_map]
  exact word_continuousAt c hre (ds.map Subtype.val) s

/-- A finite family of variable nonempty jet return words gives an actual
convergent bounded-digit series after any finite entry into the compact set. -/
theorem compact_jet_word_entry_hasSum {c : ℂ} (hc : 1 < ‖c‖) (hre : c.re ≠ 0)
    (h : ℤ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (W : Finset (List {d : ℤ // |d| ≤ h}))
    (hreturn : ∀ s ∈ K, ∃ ds ∈ W, ds ≠ [] ∧
      run (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val) ds s ∈ K)
    (entry : List {d : ℤ // |d| ≤ h})
    (hentry : run (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val) entry (1,1) ∈ K) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  obtain ⟨T, hT, states, digits, hzero, hstates, hstep⟩ :=
    orbit_from_finite_word_returns (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val)
      (fun d => jetStep_continuous_state c d.val) K hK W hreturn (1,1) entry hentry
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (decode_continuous c).continuousOn
  have hrec (n : ℕ) : decode c (states (n+1)) =
      c * decode c (states n) - ((digits n).val : ℂ) := by
    rw [hstep n]
    exact decode_step c hre (digits n).val (states n)
  have hd (n : ℕ) : ‖((digits n).val : ℂ)‖ ≤ (h:ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (digits n).property
  have hs := bounded_complex_orbit_hasSum hc hrec
    (fun n => hB (states n) (hstates n)) hd
  refine ⟨fun n => (digits n).val, fun n => (digits n).property, ?_⟩
  simpa only [hzero, decode_unit] using hs

/-- Pointwise strict finite returns and finite strict entry persist in a
complex neighborhood and construct actual bounded-digit series. -/
theorem strict_jet_word_control_persists {c₀ : ℂ} (hc : 1 < ‖c₀‖) (hre : c₀.re ≠ 0)
    (h : ℤ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ ds : List {d : ℤ // |d| ≤ h}, ds ≠ [] ∧
      run (fun d : {d : ℤ // |d| ≤ h} => jetStep c₀ d.val) ds s ∈ interior K)
    (entry : List {d : ℤ // |d| ≤ h})
    (hentry : run (fun d : {d : ℤ // |d| ≤ h} => jetStep c₀ d.val)
      entry (1,1) ∈ interior K) :
    ∀ᶠ c in 𝓝 c₀, ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  obtain ⟨W, hW, hret⟩ := compact_strict_word_return_persists
    (fun c (d : {d : ℤ // |d| ≤ h}) s => jetStep c d.val s) K hK c₀
    (fun ds s _ => bounded_word_joint_continuousAt c₀ hre h ds s) hreturn
  have hent : ∀ᶠ c in 𝓝 c₀,
      run (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val) entry (1,1) ∈ K :=
    ((bounded_word_continuousAt c₀ hre h entry (1,1)).eventually
      (isOpen_interior.eventually_mem hentry)).mono (fun _ he => interior_subset he)
  have hnorm : ∀ᶠ c : ℂ in 𝓝 c₀, 1 < ‖c‖ :=
    continuous_norm.continuousAt.eventually (eventually_gt_nhds hc)
  have hreal : ∀ᶠ c : ℂ in 𝓝 c₀, c.re ≠ 0 :=
    Complex.continuous_re.continuousAt.eventually_ne hre
  filter_upwards [hret, hent, hnorm, hreal] with c hrc hec hnc hrec
  apply compact_jet_word_entry_hasSum hnc hrec h K hK W ?_ entry hec
  intro s hs
  obtain ⟨ds, hds, hend⟩ := hrc s hs
  exact ⟨ds, hds, hW ds hds, hend⟩

/-- Nonempty variable finite-word control implies interior of the actual
integer-polynomial root core at the given complex parameter. -/
theorem strict_jet_word_control_interior_core {c₀ : ℂ}
    (hc : 1 < ‖c₀‖) (hre : c₀.re ≠ 0) (h : ℤ) (hh : 1 ≤ h)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ ds : List {d : ℤ // |d| ≤ h}, ds ≠ [] ∧
      run (fun d : {d : ℤ // |d| ≤ h} => jetStep c₀ d.val) ds s ∈ interior K)
    (entry : List {d : ℤ // |d| ≤ h})
    (hentry : run (fun d : {d : ℤ // |d| ≤ h} => jetStep c₀ d.val)
      entry (1,1) ∈ interior K) :
    c₀ ∈ interior (coreClosure h) := by
  rw [← GeometricInputs.interior_rootClosure_eq_interior_core]
  apply mem_interior_iff_mem_nhds.mpr
  have hs := strict_jet_word_control_persists hc hre h K hK hreturn entry hentry
  have hn : ∀ᶠ c : ℂ in 𝓝 c₀, 1 < ‖c‖ :=
    continuous_norm.continuousAt.eventually (eventually_gt_nhds hc)
  filter_upwards [hs, hn] with c hsc hnc
  obtain ⟨d, hd, hdSum⟩ := hsc
  exact RootSeries.exterior_series_zero_mem_rootClosure hh d hd hnc
    (by rw [hdSum.tsum_eq, sub_self])

/-- Exact specialization to the manuscript's real `(P,V)` recurrence,
allowing a different positive-length return word at each state. -/
theorem strict_real_jet_word_control_interior_core {x : ℝ} (hx : 1 < x)
    (h : ℤ) (hh : 1 ≤ h) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ ds : List {d : ℤ // |d| ≤ h}, ds ≠ [] ∧
      run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) ds s ∈ interior K)
    (entry : List {d : ℤ // |d| ≤ h})
    (hentry : run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ))
      entry (1,1) ∈ interior K) :
    (x:ℂ) ∈ interior (coreClosure h) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hnorm : 1 < ‖(x:ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx
  have heq : (fun d : {d : ℤ // |d| ≤ h} => jetStep (x:ℂ) d.val) =
      (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) := by
    funext d s
    exact jetStep_real x d.val s
  apply strict_jet_word_control_interior_core hnorm (by simpa using hx0.ne') h hh K hK
    (by simpa only [heq] using hreturn) entry
  simpa only [heq] using hentry

/-- Positive square buffers for the finite return words and entry word give
the actual real-parameter core-interior conclusion used by terminal certificates. -/
theorem buffered_real_word_control_interior_core {x : ℝ} (hx : 1 < x)
    (h : ℤ) (hh : 1 ≤ h) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η)
    (hreturn : ∀ s ∈ K, ∃ ds : List {d : ℤ // |d| ≤ h}, ds ≠ [] ∧
      ∀ t : ℝ × ℝ,
        |t.1-(run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) ds s).1| ≤ η →
        |t.2-(run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) ds s).2| ≤ η →
        t ∈ K)
    (entry : List {d : ℤ // |d| ≤ h})
    (hentry : ∀ t : ℝ × ℝ,
      |t.1-(run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) entry (1,1)).1| ≤ η →
      |t.2-(run (fun d : {d : ℤ // |d| ≤ h} => realStep x (d.val:ℝ)) entry (1,1)).2| ≤ η →
      t ∈ K) :
    (x:ℂ) ∈ interior (coreClosure h) := by
  apply strict_real_jet_word_control_interior_core hx h hh K hK ?_ entry
    (square_buffer_interior hη hentry)
  intro s hs
  obtain ⟨ds, hne, hds⟩ := hreturn s hs
  exact ⟨ds, hne, square_buffer_interior hη hds⟩

end ArithmeticTopology.FiniteWordPersistence

#print axioms ArithmeticTopology.FiniteWordPersistence.compact_strict_word_return_persists
#print axioms ArithmeticTopology.FiniteWordPersistence.wordEnvelope_isCompact
#print axioms ArithmeticTopology.FiniteWordPersistence.intermediate_mem_wordEnvelope
#print axioms ArithmeticTopology.FiniteWordPersistence.orbit_from_finite_word_returns
#print axioms ArithmeticTopology.FiniteWordPersistence.jetStep_continuous_state
#print axioms ArithmeticTopology.FiniteWordPersistence.bounded_word_joint_continuousAt
#print axioms ArithmeticTopology.FiniteWordPersistence.compact_jet_word_entry_hasSum
#print axioms ArithmeticTopology.FiniteWordPersistence.strict_jet_word_control_persists
#print axioms ArithmeticTopology.FiniteWordPersistence.strict_jet_word_control_interior_core
#print axioms ArithmeticTopology.FiniteWordPersistence.strict_real_jet_word_control_interior_core
#print axioms ArithmeticTopology.FiniteWordPersistence.buffered_real_word_control_interior_core
