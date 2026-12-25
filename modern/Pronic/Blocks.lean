import Pronic.Separation

/-!
# The separation radius and the separation theorem

`Radius h m t ρ` collects what the compactness of the space of coefficient sequences gives in a
neighbourhood of a reference double zero `t`: the comparison inequalities, which exclude double zeros
at `t` itself, exclude qualifying zeros within `ρ` of `t`. `Radius.separation` is Lemma 4.2(ii) of the
paper, and `Radius.lower_by_one` is (4.3): a negative departure lowers its first digit by exactly one.
-/

open Filter Topology Set
open scoped ComplexConjugate

namespace Pronic.Cascade

noncomputable section

theorem eventually_not_Q {B : ℤ} {E : ℕ → ℤ} {z₀ : ℂ} (hz : ‖z₀‖ < 1) (hB : Bdd B E)
    (hn : ¬ Q E z₀) : ∀ᶠ p in 𝓝 ((z₀, E) : ℂ × (ℕ → ℤ)), Bdd B p.2 → ¬ Q p.2 p.1 := by
  have h1 : Tendsto (fun p : ℂ × (ℕ → ℤ) => p.1) (𝓝 (z₀, E) ⊓ 𝓟 {p | Bdd B p.2}) (𝓝 z₀) :=
    (continuous_fst.tendsto (z₀, E)).mono_left inf_le_left
  have h2 : Tendsto (fun p : ℂ × (ℕ → ℤ) => p.2) (𝓝 (z₀, E) ⊓ 𝓟 {p | Bdd B p.2}) (𝓝 E) :=
    (continuous_snd.tendsto (z₀, E)).mono_left inf_le_left
  have h3 : ∀ᶠ p in 𝓝 ((z₀, E) : ℂ × (ℕ → ℤ)) ⊓ 𝓟 {p | Bdd B p.2}, Bdd B p.2 :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  refine eventually_inf_principal.1 (?_ : ∀ᶠ p in 𝓝 ((z₀, E) : ℂ × (ℕ → ℤ)) ⊓ 𝓟 {p | Bdd B p.2}, _)
  rcases not_and_or.1 hn with h | h
  · filter_upwards [(tendsto_val hz hB h1 h2 h3).eventually_ne h] with p hp hq using hp hq.1
  · filter_upwards [(tendsto_dval hz hB h1 h2 h3).eventually_ne h] with p hp hq using hp hq.2

/-- The properties of a separation radius. -/
structure Radius (h m : ℤ) (t ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt0 : ρ < t
  lt1 : t + ρ < 1
  S1 : ∀ z : ℂ, ‖z - t‖ ≤ ρ → ∀ E, Bdd (2 * h) E → E 0 ≤ -1 → E 1 ≤ h - m → ¬ Q E z
  S2 : ∀ (τ : ℝ) (z : ℂ), |τ - t| ≤ ρ → ‖z - t‖ ≤ ρ → ∀ C D, Bdd (2 * h) C → 1 ≤ C 0 →
    (∀ i, 2 ≤ i → C i ≤ h - m) → Bdd (2 * h) D → (∀ i, D i ≤ h - m) → NegLead D →
    0 ≤ rval D τ → val C z = val D z → dval C z ≠ dval D z
  S3 : ∀ τ : ℝ, |τ - t| ≤ ρ → ((h - m : ℤ) : ℝ) * τ / (1 - τ) < 2
  S4 : ∀ (s : ℝ) (z : ℂ), |s - t| ≤ ρ → ‖z - t‖ ≤ ρ → ∀ c, Bdd h c → 1 ≤ c 0 → Q c z →
    0 < (sval c s z).re

variable {h m : ℤ} {a : ℕ → ℤ} {t ρ : ℝ}

theorem Radius.mono (P : Radius h m t ρ) {ρ' : ℝ} (h0 : 0 < ρ') (h1 : ρ' ≤ ρ) : Radius h m t ρ' where
  pos := h0
  lt0 := lt_of_le_of_lt h1 P.lt0
  lt1 := by linarith [P.lt1]
  S1 := fun z hz => P.S1 z (hz.trans h1)
  S2 := fun τ z hτ hz => P.S2 τ z (hτ.trans h1) (hz.trans h1)
  S3 := fun τ hτ => P.S3 τ (hτ.trans h1)
  S4 := fun s z hs hz => P.S4 s z (hs.trans h1) (hz.trans h1)

theorem isClosed_negLead : IsClosed {D : ℕ → ℤ | NegLead D} := by
  have e : {D : ℕ → ℤ | NegLead D} = ⋂ i, {D : ℕ → ℤ | (∀ j < i, D j = 0) → D i ≤ 0} := by
    ext D; simp [NegLead]
  rw [e]
  refine isClosed_iInter fun i => ?_
  have e2 : {D : ℕ → ℤ | (∀ j < i, D j = 0) → D i ≤ 0} =
      (⋂ j ∈ Finset.range i, {D : ℕ → ℤ | D j ∈ ({0} : Set ℤ)})ᶜ ∪ {D : ℕ → ℤ | D i ∈ Iic (0 : ℤ)} := by
    ext D
    simp only [mem_union, mem_compl_iff, mem_iInter, Finset.mem_range, mem_singleton_iff, mem_Iic]
    exact imp_iff_not_or
  rw [e2]
  refine IsClosed.union ?_ (isClosed_coord i _)
  exact (isOpen_biInter_finset fun j _ => isOpen_coord j _).isClosed_compl

theorem Ref.eventually_S1 (R : Ref h m a t) : ∀ᶠ z in 𝓝 (t : ℂ), ∀ E, Bdd (2 * h) E → E 0 ≤ -1 →
    E 1 ≤ h - m → ¬ Q E z := by
  have hK : IsCompact ({E : ℕ → ℤ | Bdd (2 * h) E} ∩
      ({E | E 0 ∈ Iic (-1 : ℤ)} ∩ {E | E 1 ∈ Iic (h - m)})) :=
    (isCompact_bdd _).inter_right ((isClosed_coord _ _).inter (isClosed_coord _ _))
  have := hK.eventually_forall_of_forall_eventually (x₀ := (t : ℂ))
    (P := fun z E => Bdd (2 * h) E → ¬ Q E z)
    fun E hE => eventually_not_Q R.norm_t hE.1 (R.not_Q_neg hE.1 hE.2.1 hE.2.2)
  filter_upwards [this] with z hz E h1 h2 h3 using hz E ⟨h1, h2, h3⟩ h1

theorem rval_eq_re (c : ℕ → ℤ) (t : ℝ) : rval c t = (val c t).re := by
  rw [val_ofReal, Complex.ofReal_re]

theorem Ref.eventually_S2 (R : Ref h m a t) : ∀ᶠ x in 𝓝 ((t, (t : ℂ)) : ℝ × ℂ), ∀ C D,
    Bdd (2 * h) C → 1 ≤ C 0 → (∀ i, 2 ≤ i → C i ≤ h - m) → Bdd (2 * h) D → (∀ i, D i ≤ h - m) →
    NegLead D → 0 ≤ rval D x.1 → val C x.2 = val D x.2 → dval C x.2 ≠ dval D x.2 := by
  have hK1 : IsCompact ({C : ℕ → ℤ | Bdd (2 * h) C} ∩
      ({C | C 0 ∈ Ici (1 : ℤ)} ∩ ⋂ i, {C : ℕ → ℤ | 2 ≤ i → C i ≤ h - m})) := by
    refine (isCompact_bdd _).inter_right ((isClosed_coord _ _).inter (isClosed_iInter fun i => ?_))
    by_cases hi : 2 ≤ i
    · simpa [hi] using isClosed_coord i (Iic (h - m))
    · simp [hi]
  have hK2 : IsCompact ({D : ℕ → ℤ | Bdd (2 * h) D} ∩
      ((⋂ i, {D : ℕ → ℤ | D i ∈ Iic (h - m)}) ∩ {D | NegLead D})) :=
    (isCompact_bdd _).inter_right ((isClosed_iInter fun i => isClosed_coord i _).inter isClosed_negLead)
  have := (hK1.prod hK2).eventually_forall_of_forall_eventually (x₀ := ((t, (t : ℂ)) : ℝ × ℂ))
    (P := fun x y => Bdd (2 * h) y.1 ∧ Bdd (2 * h) y.2 → 0 ≤ (val y.2 (x.1 : ℂ)).re →
      val y.1 x.2 = val y.2 x.2 → dval y.1 x.2 ≠ dval y.2 x.2) ?_
  · filter_upwards [this] with x hx C D h1 h2 h3 h4 h5 h6 h7
    rw [rval_eq_re] at h7
    exact hx (C, D) ⟨⟨h1, h2, mem_iInter.2 h3⟩, h4, mem_iInter.2 h5, h6⟩ ⟨h1, h4⟩ h7
  · rintro ⟨C, D⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    have h3' : ∀ i, 2 ≤ i → C i ≤ h - m := fun i => mem_iInter.1 h3 i
    have h5' : ∀ i, D i ≤ h - m := fun i => mem_iInter.1 h5 i
    set x₀ : ℝ × ℂ := (t, (t : ℂ))
    set S : Set ((ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ))) := {p | Bdd (2 * h) p.2.1 ∧ Bdd (2 * h) p.2.2}
    set l := 𝓝 ((x₀, (C, D)) : (ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ))) ⊓ 𝓟 S
    have hmono : l ≤ 𝓝 (x₀, (C, D)) := inf_le_left
    have t1 : Tendsto (fun p : (ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ)) => ((p.1.1 : ℝ) : ℂ)) l (𝓝 (t : ℂ)) :=
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).tendsto
        (x₀, (C, D))).mono_left hmono
    have t2 : Tendsto (fun p : (ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ)) => p.1.2) l (𝓝 (t : ℂ)) :=
      ((continuous_snd.comp continuous_fst).tendsto (x₀, (C, D))).mono_left hmono
    have t3 : Tendsto (fun p : (ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ)) => p.2.1) l (𝓝 C) :=
      ((continuous_fst.comp continuous_snd).tendsto (x₀, (C, D))).mono_left hmono
    have t4 : Tendsto (fun p : (ℝ × ℂ) × ((ℕ → ℤ) × (ℕ → ℤ)) => p.2.2) l (𝓝 D) :=
      ((continuous_snd.comp continuous_snd).tendsto (x₀, (C, D))).mono_left hmono
    have hS : ∀ᶠ p in l, Bdd (2 * h) p.2.1 ∧ Bdd (2 * h) p.2.2 :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have hS1 : ∀ᶠ p in l, Bdd (2 * h) p.2.1 := hS.mono fun _ h => h.1
    have hS2 : ∀ᶠ p in l, Bdd (2 * h) p.2.2 := hS.mono fun _ h => h.2
    have v1 := tendsto_val R.norm_t h1 t2 t3 hS1
    have v2 := tendsto_val R.norm_t h4 t2 t4 hS2
    have v3 := tendsto_dval R.norm_t h1 t2 t3 hS1
    have v4 := tendsto_dval R.norm_t h4 t2 t4 hS2
    have v5 := (Complex.continuous_re.tendsto _).comp (tendsto_val R.norm_t h4 t1 t4 hS2)
    refine eventually_inf_principal.1 (?_ : ∀ᶠ p in l, _)
    by_cases c1 : val C t = val D t
    · by_cases c2 : dval C t = dval D t
      · -- then `D` is negative at `t`
        have c3 : (val D t).re < 0 := by
          by_contra hcon
          rw [not_lt, ← rval_eq_re] at hcon
          have e1 : rval C t = rval D t := by rw [rval_eq_re, rval_eq_re, c1]
          have e2 : rder C t = rder D t := by
            have h7 := ofReal_mul_dval C t
            have h8 := ofReal_mul_dval D t
            rw [c2, h8] at h7
            exact_mod_cast h7.symm
          have h9 := pos_ineq h1 h2 h3' R.t0 R.t1 R.I2
          have h10 := NegLead.le h4 h5' h6 R.t0 R.t1 R.I3 hcon
          rw [e1, e2] at h9
          linarith
        filter_upwards [v5.eventually (gt_mem_nhds c3)] with p hp h7
        exact absurd h7 (not_le.2 hp)
      · filter_upwards [(v3.sub v4).eventually_ne (sub_ne_zero.2 c2)] with p hp _ _ h8
        exact hp (sub_eq_zero.2 h8)
    · filter_upwards [(v1.sub v2).eventually_ne (sub_ne_zero.2 c1)] with p hp _ h8
      exact absurd (sub_eq_zero.2 h8) hp

theorem Ref.eventually_S4 (R : Ref h m a t) : ∀ᶠ x in 𝓝 ((t, (t : ℂ)) : ℝ × ℂ), ∀ c, Bdd h c →
    1 ≤ c 0 → Q c x.2 → 0 < (sval c x.1 x.2).re := by
  have hK : IsCompact ({c : ℕ → ℤ | Bdd h c} ∩ {c | c 0 ∈ Ici (1 : ℤ)}) :=
    (isCompact_bdd _).inter_right (isClosed_coord _ _)
  have := hK.eventually_forall_of_forall_eventually (x₀ := ((t, (t : ℂ)) : ℝ × ℂ))
    (P := fun x c => Bdd h c → Q c x.2 → 0 < (sval c x.1 x.2).re) ?_
  · filter_upwards [this] with x hx c h1 h2 using hx c ⟨h1, h2⟩ h1
  · rintro c ⟨h1, h2⟩
    by_cases hQ : Q c t
    · have hca := R.unique h1 h2 hQ
      subst hca
      set x₀ : ℝ × ℂ := (t, (t : ℂ))
      set l := 𝓝 ((x₀, c) : (ℝ × ℂ) × (ℕ → ℤ)) ⊓ 𝓟 {p | Bdd h p.2}
      have hmono : l ≤ 𝓝 (x₀, c) := inf_le_left
      have t1 : Tendsto (fun p : (ℝ × ℂ) × (ℕ → ℤ) => ((p.1.1 : ℝ) : ℂ)) l (𝓝 (t : ℂ)) :=
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).tendsto
          (x₀, c)).mono_left hmono
      have t2 : Tendsto (fun p : (ℝ × ℂ) × (ℕ → ℤ) => p.1.2) l (𝓝 (t : ℂ)) :=
        ((continuous_snd.comp continuous_fst).tendsto (x₀, c)).mono_left hmono
      have t3 : Tendsto (fun p : (ℝ × ℂ) × (ℕ → ℤ) => p.2) l (𝓝 c) :=
        (continuous_snd.tendsto (x₀, c)).mono_left hmono
      have hS : ∀ᶠ p in l, Bdd h p.2 := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
      have v := (Complex.continuous_re.tendsto _).comp (tendsto_sval R.norm_t R.norm_t h1 t1 t2 t3 hS)
      refine eventually_inf_principal.1 (?_ : ∀ᶠ p in l, _)
      filter_upwards [v.eventually (lt_mem_nhds R.sval_pos)] with p hp _ using hp
    · have h3 := eventually_not_Q R.norm_t h1 hQ
      have h4 : Tendsto (fun p : (ℝ × ℂ) × (ℕ → ℤ) => ((p.1.2, p.2) : ℂ × (ℕ → ℤ)))
          (𝓝 (((t, (t : ℂ)) : ℝ × ℂ), c)) (𝓝 ((t : ℂ), c)) :=
        Continuous.tendsto (by fun_prop) _
      filter_upwards [h4.eventually h3] with p hp h5 h6 using absurd h6 (hp h5)

/-- A separation radius exists. -/
theorem Ref.exists_radius (R : Ref h m a t) : ∃ ρ, Radius h m t ρ := by
  obtain ⟨r1, h1, H1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 R.eventually_S1
  obtain ⟨r2, h2, H2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 R.eventually_S2
  obtain ⟨r4, h4, H4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 R.eventually_S4
  have hS3 : ∀ᶠ τ in 𝓝 t, ((h - m : ℤ) : ℝ) * τ / (1 - τ) < 2 := by
    have hc : ContinuousAt (fun τ : ℝ => ((h - m : ℤ) : ℝ) * τ / (1 - τ)) t := by
      have : (1 : ℝ) - t ≠ 0 := by linarith [R.t1]
      fun_prop (disch := assumption)
    exact hc.eventually (gt_mem_nhds R.I1)
  obtain ⟨r3, h3, H3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hS3
  have ht0 := R.t0
  have ht1 := R.t1
  obtain ⟨ρ, e0, e1, e2, e3, e4, e5, e6⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r1 ∧ ρ ≤ r2 ∧ ρ ≤ r3 ∧ ρ ≤ r4 ∧
      ρ ≤ t / 2 ∧ ρ ≤ (1 - t) / 2 :=
    ⟨min (min (min r1 r2) (min r3 r4)) (min (t / 2) ((1 - t) / 2)),
      lt_min (lt_min (lt_min h1 h2) (lt_min h3 h4)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have mem : ∀ {r : ℝ} (τ : ℝ) (z : ℂ), ρ ≤ r → |τ - t| ≤ ρ → ‖z - t‖ ≤ ρ →
      ((τ, z) : ℝ × ℂ) ∈ Metric.closedBall ((t, (t : ℂ)) : ℝ × ℂ) r := by
    intro r τ z hr hτ hz
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm]
    exact ⟨hτ.trans hr, hz.trans hr⟩
  refine ⟨ρ, e0, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact H1 (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.trans e1)
  · intro τ z hτ hz C D i1 i2 i3 i4 i5 i6 i7 i8
    have H := H2 (x := (τ, z)) (mem τ z e2 hτ hz)
    exact H C D i1 i2 i3 i4 i5 i6 i7 i8
  · intro τ hτ
    exact H3 (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hτ.trans e3)
  · intro s z hs hz c i1 i2 i3
    have H := H4 (x := (s, z)) (mem s z e4 hs hz)
    exact H c i1 i2 i3

/-! ### Consequences -/

theorem Radius.real (P : Radius h m t ρ) {s : ℝ} (hs : |s - t| ≤ ρ) : 0 < s ∧ s < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  constructor <;> linarith [P.lt0, P.lt1]

theorem Radius.norm_lt (P : Radius h m t ρ) {z : ℂ} (hz : ‖z - t‖ ≤ ρ) : ‖z‖ < 1 := by
  have h1 : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [P.lt0, P.pos])]
  calc ‖z‖ = ‖(z - t) + t‖ := by ring_nf
    _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
    _ < 1 := by rw [h1]; linarith [P.lt1]

theorem Radius.ne_zero (P : Radius h m t ρ) {z : ℂ} (hz : ‖z - t‖ ≤ ρ) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [P.lt0, P.pos])] at hz
  linarith [P.lt0]

/-- A series with a qualifying zero `z` near `t` equals `|s - z|²` times a positive number at the
real points `s` near `t`. -/
theorem Radius.rval_eq (P : Radius h m t ρ) {c : ℕ → ℤ} (hc : Bdd h c) {z : ℂ}
    (hz : ‖z - t‖ ≤ ρ) (hQ : Q c z) {s : ℝ} (hs : |s - t| ≤ ρ) :
    rval c s = Complex.normSq (s - z) * (sval c s z).re := by
  have hs1 : ‖(s : ℂ)‖ < 1 := by
    have := P.real hs
    rw [Complex.norm_real, Real.norm_of_nonneg this.1.le]
    exact this.2
  have e := val_taylor hc hs1 (P.norm_lt hz)
  rw [hQ.1, hQ.2, mul_zero, zero_add, zero_add] at e
  have e2 : ((s : ℂ) - z) * (s - conj z) = (Complex.normSq (s - z) : ℂ) := by
    rw [← Complex.mul_conj]
    simp
  rw [e2] at e
  rw [rval_eq_re, e, Complex.re_ofReal_mul]

theorem Radius.nonneg (P : Radius h m t ρ) {c : ℕ → ℤ} (hc : Bdd h c) (hc0 : 1 ≤ c 0) {z : ℂ}
    (hz : ‖z - t‖ ≤ ρ) (hQ : Q c z) {s : ℝ} (hs : |s - t| ≤ ρ) : 0 ≤ rval c s := by
  rw [P.rval_eq hc hz hQ hs]
  exact mul_nonneg (Complex.normSq_nonneg _) (P.S4 s z hs hz c hc hc0 hQ).le

theorem Radius.rval_pos (P : Radius h m t ρ) {c : ℕ → ℤ} (hc : Bdd h c) (hc0 : 1 ≤ c 0) {z : ℂ}
    (hz : ‖z - t‖ ≤ ρ) (hQ : Q c z) {s : ℝ} (hs : |s - t| ≤ ρ) (hne : (s : ℂ) ≠ z) :
    0 < rval c s := by
  rw [P.rval_eq hc hz hQ hs]
  exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 hne)) (P.S4 s z hs hz c hc hc0 hQ)

/-- The block of negative departures from `G` with degrees in `[N, j)`. -/
def Block (G : ℕ → ℤ) (N j : ℕ) : Set (ℕ → ℤ) :=
  {c | ∃ l, N ≤ l ∧ l < j ∧ (∀ i < l, c i = G i) ∧ c l < G l}

/-- A series with the digit bounds of the reference and a real zero `τ` near `t`. -/
structure Near (h m : ℤ) (t ρ : ℝ) (G : ℕ → ℤ) (τ : ℝ) : Prop where
  bdd : Bdd h G
  g0 : G 0 = 1
  dig : ∀ j, 2 ≤ j → m ≤ G j
  near : |τ - t| ≤ ρ
  zero : rval G τ = 0

/-- A negative departure with a qualifying zero lowers its first digit by exactly one. -/
theorem Radius.lower_by_one (P : Radius h m t ρ) {G : ℕ → ℤ} {τ : ℝ} (hG : Near h m t ρ G τ)
    {c : ℕ → ℤ} (hc : Bdd h c) (hc0 : 1 ≤ c 0) {z : ℂ} (hz : ‖z - t‖ ≤ ρ) (hQ : Q c z) {l : ℕ}
    (hl : 1 ≤ l) (hlt : ∀ i < l, c i = G i) : G l - 1 ≤ c l := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨h0, h1⟩ := P.real hG.near
  have h2 := P.nonneg hc hc0 hz hQ hG.near
  have h3 := rval_sub_shift hc hG.bdd hlt h0 h1
  rw [hG.zero, sub_zero] at h3
  have h4 : rval (fun i => c (i + l) - G (i + l)) τ < 0 := by
    refine two_ineq (l := h - m) (hc.sub_shift hG.bdd l) ?_ (fun i hi => ?_) h0 h1 (P.S3 τ hG.near)
    · show c (0 + l) - G (0 + l) ≤ -2
      rw [zero_add]; omega
    · have h5 := hG.dig (i + l) (by omega)
      have h6 := (abs_le.1 (hc (i + l))).2
      show c (i + l) - G (i + l) ≤ h - m
      omega
  have h5 : τ ^ l * rval (fun i => c (i + l) - G (i + l)) τ < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h4
  linarith

/-- **Separation.** Near `t`, a series in the block of negative departures from `G` with degrees in
`[N, j)` shares no qualifying zero with an admissible series outside the block, if `G_N > m` and
`G_j > m`. -/
theorem Radius.separation (P : Radius h m t ρ) {G : ℕ → ℤ} {τ : ℝ} (hG : Near h m t ρ G τ)
    {N j : ℕ} (hN : 2 ≤ N) (hGN : m < G N) (hGj : m < G j) {c c' : ℕ → ℤ}
    (hc : Bdd h c) (hc0 : 1 ≤ c 0) (hc' : Bdd h c') (hc0' : 1 ≤ c' 0) (hcB : c ∉ Block G N j)
    (hcB' : c' ∈ Block G N j) {z : ℂ} (hz : ‖z - t‖ ≤ ρ) (h1 : Q c z) (h2 : Q c' z) : False := by
  classical
  obtain ⟨l, hNl, hlj, hl1, hl2⟩ := hcB'
  have hz1 := P.norm_lt hz
  have hz0 := P.ne_zero hz
  by_cases hagree : ∀ i ≤ l, c i = G i
  · -- `c` agrees with `G` up to degree `l`: compare at degree `l`
    have h3 : ∀ i < l, c' i = c i := fun i hi => by rw [hl1 i hi, hagree i hi.le]
    have h4 : m ≤ c (l + 1) := by
      rcases lt_or_ge (c (l + 1)) (G (l + 1)) with h5 | h5
      · -- a negative departure at `l + 1` lies outside the block only if `l + 1 = j`
        have h6 : ¬ l + 1 < j := fun h7 =>
          hcB ⟨l + 1, by omega, h7, fun i hi => hagree i (by omega), h5⟩
        have h7 : l + 1 = j := by omega
        have h8 := P.lower_by_one hG hc hc0 hz h1 (l := l + 1) (by omega)
          (fun i hi => hagree i (by omega))
        rw [h7] at h8 ⊢
        omega
      · have := hG.dig (l + 1) (by omega)
        omega
    refine P.S1 z hz _ (hc'.sub_shift hc l) ?_ ?_ (h2.sub_shift hc' hc h3 hz1 hz0 h1)
    · show c' (0 + l) - c (0 + l) ≤ -1
      rw [zero_add, hagree l le_rfl]; omega
    · have h5 := (abs_le.1 (hc' (1 + l))).2
      show c' (1 + l) - c (1 + l) ≤ h - m
      rw [add_comm 1 l] at h5 ⊢
      omega
  · simp only [not_forall, exists_prop] at hagree
    -- the first departure of `c` from `G`
    set k := Nat.find hagree with hk
    obtain ⟨hkl, hk1⟩ : k ≤ l ∧ c k ≠ G k := Nat.find_spec hagree
    have hk2 : ∀ i < k, c i = G i := fun i hi => by
      by_contra hcon
      exact Nat.find_min hagree hi ⟨(hi.le.trans hkl), hcon⟩
    rcases lt_or_gt_of_ne hk1 with h3 | h3
    · -- negative departure, necessarily of degree below `N`
      have hkN : k < N := by
        by_contra hcon
        exact hcB ⟨k, not_lt.1 hcon, lt_of_le_of_lt hkl hlj, hk2, h3⟩
      have hk0 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h4 | h4
        · rw [h4, hG.g0] at h3; omega
        · exact h4
      have h4 : ∀ i < k, c i = c' i := fun i hi => by rw [hk2 i hi, hl1 i (by omega)]
      have h5 : m ≤ c' (k + 1) := by
        rcases lt_or_ge (k + 1) l with h6 | h6
        · rw [hl1 _ h6]; exact hG.dig _ (by omega)
        · have h7 : l = N := by omega
          have h8 : k + 1 = l := by omega
          have h9 := P.lower_by_one hG hc' hc0' hz h2 (l := l) (by omega) hl1
          rw [h8]
          rw [h7] at h9 ⊢
          omega
      refine P.S1 z hz _ (hc.sub_shift hc' k) ?_ ?_ (h1.sub_shift hc hc' h4 hz1 hz0 h2)
      · show c (0 + k) - c' (0 + k) ≤ -1
        rw [zero_add, hl1 k (by omega)]; omega
      · have h6 := (abs_le.1 (hc (1 + k))).2
        show c (1 + k) - c' (1 + k) ≤ h - m
        rw [add_comm 1 k] at h6 ⊢
        omega
    · -- positive departure of degree at most `l`
      have h4 : ∀ i < k, c i = c' i := fun i hi => by rw [hk2 i hi, hl1 i (by omega)]
      obtain ⟨hτ0, hτ1⟩ := P.real hG.near
      have e1 := val_sub_shift hc hG.bdd hk2 hz1
      have e2 := val_sub_shift hc' hG.bdd (fun i hi => (h4 i hi).symm.trans (hk2 i hi)) hz1
      have e3 := dval_sub_shift hc hG.bdd hk2 hz1
      have e4 := dval_sub_shift hc' hG.bdd (fun i hi => (h4 i hi).symm.trans (hk2 i hi)) hz1
      rw [h1.1] at e1
      rw [h2.1] at e2
      rw [h1.2] at e3
      rw [h2.2] at e4
      have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz0
      have hzk' : conj z ^ k ≠ 0 := pow_ne_zero _ (by simpa using hz0)
      have e5 : val (fun i => c (i + k) - G (i + k)) z = val (fun i => c' (i + k) - G (i + k)) z :=
        mul_left_cancel₀ hzk (e1.symm.trans e2)
      have e6 : dval (fun i => c (i + k) - G (i + k)) z = dval (fun i => c' (i + k) - G (i + k)) z := by
        rw [e5] at e3
        exact mul_left_cancel₀ hzk' (add_right_cancel (e3.symm.trans e4))
      have h7 : 0 ≤ rval (fun i => c' (i + k) - G (i + k)) τ := by
        have h8 := P.nonneg hc' hc0' hz h2 hG.near
        have h9 := rval_sub_shift hc' hG.bdd (fun i hi => (h4 i hi).symm.trans (hk2 i hi)) hτ0 hτ1
        rw [hG.zero, sub_zero] at h9
        rw [h9] at h8
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h8
      refine P.S2 τ z hG.near hz _ _ (hc.sub_shift hG.bdd k) ?_ (fun i hi => ?_)
        (hc'.sub_shift hG.bdd k) (fun i => ?_) ?_ h7 e5 e6
      · show 1 ≤ c (0 + k) - G (0 + k)
        rw [zero_add]; omega
      · have h5 := hG.dig (i + k) (by omega)
        have h6 := (abs_le.1 (hc (i + k))).2
        show c (i + k) - G (i + k) ≤ h - m
        omega
      · show c' (i + k) - G (i + k) ≤ h - m
        rcases lt_or_ge (i + k) l with h5 | h5
        · rw [hl1 _ h5]
          have := (abs_le.1 (hG.bdd 2)).2
          have := hG.dig 2 le_rfl
          omega
        · have h5' := hG.dig (i + k) (by omega)
          have h6 := (abs_le.1 (hc' (i + k))).2
          omega
      · intro i hi
        show c' (i + k) - G (i + k) ≤ 0
        rcases lt_trichotomy (i + k) l with h5 | h5 | h5
        · rw [hl1 _ h5]; omega
        · rw [h5]; omega
        · exfalso
          have : c' (l - k + k) - G (l - k + k) = 0 := hi (l - k) (by omega)
          rw [show l - k + k = l by omega] at this
          omega

end

end Pronic.Cascade
