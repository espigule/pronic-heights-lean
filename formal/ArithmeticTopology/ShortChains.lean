import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit short chains in an ordered finite contraction system

The carrier need not be connected.  Finite-depth induction replaces the
bottleneck infimum/supremum in manuscript Lemma `low:lem:chains`.
`ReflTransGen` is the inductive existence of a finite chain, including the
empty chain when the endpoints agree.
-/
noncomputable section
open Filter Relation
open scoped Topology
namespace ArithmeticTopology.ShortChains

variable {S : Type*} [PseudoMetricSpace S]

/-- Existence of a finite chain whose every step is at most `ε`. -/
def ChainLE (ε : ℝ) (x y : S) : Prop :=
  Relation.ReflTransGen (fun a b : S => dist a b ≤ ε) x y

/-- Reversing a chain preserves its step bound. -/
theorem chainLE_symm {ε : ℝ} {x y : S} (h : ChainLE ε x y) : ChainLE ε y x :=
  Relation.ReflTransGen.symmetric (fun _ _ hab => by simpa [dist_comm] using hab) h

/-- Increasing the permitted step bound preserves a finite chain. -/
theorem chainLE_mono {ε η : ℝ} (he : ε ≤ η) {x y : S} (h : ChainLE ε x y) :
    ChainLE η x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => hab.trans he) h

/-- Mapping a chain under a contraction scales the bound. -/
theorem chainLE_map {r ε : ℝ} (hr : 0 ≤ r) (f : S → S)
    (hf : ∀ x y, dist (f x) (f y) ≤ r * dist x y) {x y : S} (h : ChainLE ε x y) :
    ChainLE (r * ε) (f x) (f y) :=
  Relation.ReflTransGen.lift f (fun a b hab =>
    (hf a b).trans (mul_le_mul_of_nonneg_left hab hr)) h

/-- Connectedness at a fixed chain scale propagates through ordered pieces
whose consecutive images possess a bridge at that same scale. -/
theorem chainLE_across_ordered_pieces {n : ℕ} (F : Fin (n + 1) → S → S) {ε : ℝ}
    (hwithin : ∀ i a b, ChainLE ε (F i a) (F i b))
    (hbridge : ∀ i : Fin n, ∃ a b, dist (F i.castSucc a) (F i.succ b) ≤ ε)
    (i j : Fin (n + 1)) (a b : S) : ChainLE ε (F i a) (F j b) := by
  have hfrom (k : Fin (n + 1)) : ∀ c, ChainLE ε (F 0 a) (F k c) := by
    induction k using Fin.induction with
    | zero => exact fun c => hwithin 0 a c
    | succ k ih =>
      intro c
      obtain ⟨u, v, huv⟩ := hbridge k
      exact ((ih u).trans (Relation.ReflTransGen.single huv)).trans (hwithin k.succ v c)
  exact (chainLE_symm (hfrom i a)).trans (hfrom j b)

/-- The contraction of one finite-depth step bound fits the next bound. -/
theorem contraction_step_bound {r δ D : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ : 0 ≤ δ) (m : ℕ) :
    r * max δ (D * r ^ m) ≤ max δ (D * r ^ (m + 1)) := by
  rw [mul_max_of_nonneg _ _ hr0]
  apply max_le
  · exact (mul_le_of_le_one_left hδ hr1).trans (le_max_left _ _)
  · have he : r * (D * r ^ m) = D * r ^ (m + 1) := by rw [pow_succ]; ring
    rw [he]
    exact le_max_right _ _

/-- Explicit finite-depth chain construction. Neither connectedness nor
compactness of the carrier is assumed. Adjacent bridge witnesses suffice. -/
theorem finite_depth_chains {n : ℕ} (F : Fin (n + 1) → S → S) {r δ D : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 ≤ δ)
    (hdiam : ∀ x y : S, dist x y ≤ D)
    (hcontract : ∀ i x y, dist (F i x) (F i y) ≤ r * dist x y)
    (hcover : ∀ x : S, ∃ i y, F i y = x)
    (hbridge : ∀ i : Fin n, ∃ a b, dist (F i.castSucc a) (F i.succ b) ≤ δ)
    (m : ℕ) (x y : S) : ChainLE (max δ (D * r ^ m)) x y := by
  induction m generalizing x y with
  | zero =>
    apply Relation.ReflTransGen.single
    simpa only [pow_zero, mul_one] using (hdiam x y).trans (le_max_right δ D)
  | succ m ih =>
    have hwithin : ∀ i a b, ChainLE (max δ (D * r ^ (m + 1))) (F i a) (F i b) := by
      intro i a b
      exact chainLE_mono (contraction_step_bound hr0 hr1 hδ m)
        (chainLE_map hr0 (F i) (hcontract i) (ih a b))
    have hbridges : ∀ i : Fin n, ∃ a b,
        dist (F i.castSucc a) (F i.succ b) ≤ max δ (D * r ^ (m + 1)) := by
      intro i
      obtain ⟨a, b, hab⟩ := hbridge i
      exact ⟨a, b, hab.trans (le_max_left _ _)⟩
    obtain ⟨i, a, rfl⟩ := hcover x
    obtain ⟨j, b, rfl⟩ := hcover y
    exact chainLE_across_ordered_pieces F hwithin hbridges i j a b

/-- Arbitrarily short excess above the actual adjacent gap. This is the
short-chain conclusion used in the crossing argument, even for disconnected
carriers: every step is strictly smaller than `δ+τ`. -/
theorem short_chains {n : ℕ} (F : Fin (n + 1) → S → S) {r δ D : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : 0 ≤ δ)
    (hdiam : ∀ x y : S, dist x y ≤ D)
    (hcontract : ∀ i x y, dist (F i x) (F i y) ≤ r * dist x y)
    (hcover : ∀ x : S, ∃ i y, F i y = x)
    (hbridge : ∀ i : Fin n, ∃ a b, dist (F i.castSucc a) (F i.succ b) ≤ δ)
    {τ : ℝ} (hτ : 0 < τ) (x y : S) :
    Relation.ReflTransGen (fun a b : S => dist a b < δ + τ) x y := by
  have hnull : Tendsto (fun m : ℕ => D * r ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul D
  obtain ⟨m, hm⟩ := (hnull.eventually_lt_const (by linarith : 0 < δ + τ)).exists
  have hmax : max δ (D * r ^ m) < δ + τ := max_lt (by linarith) hm
  exact Relation.ReflTransGen.mono (fun _ _ hab => hab.trans_lt hmax)
    (finite_depth_chains F hr0 hr1.le hδ hdiam hcontract hcover hbridge m x y)


/-- Compactness supplies the attained adjacent gap and finite diameter in the
short-chain theorem. The common-gap identity is exactly translation invariance
for consecutive collinear pieces. All other chain hypotheses are derived. -/
theorem compact_ordered_short_chains [CompactSpace S] [Nonempty S]
    {n : ℕ} (hn : 1 ≤ n) (F : Fin (n + 1) → S → S) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : ∀ i x y, dist (F i x) (F i y) ≤ r * dist x y)
    (hcover : ∀ x : S, ∃ i y, F i y = x)
    (hgap : ∀ i : Fin n, ∀ a b,
      dist (F i.castSucc a) (F i.succ b) =
        dist (F 0 a) (F ⟨1, by omega⟩ b)) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      (∃ a b, dist (F 0 a) (F ⟨1, by omega⟩ b) = δ) ∧
      (∀ a b, δ ≤ dist (F 0 a) (F ⟨1, by omega⟩ b)) ∧
      ∀ τ : ℝ, 0 < τ → ∀ x y : S,
        Relation.ReflTransGen (fun a b : S => dist a b < δ + τ) x y := by
  have hcont (i : Fin (n + 1)) : Continuous (F i) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r, hr0⟩) (hcontract i)).continuous
  have hc : Continuous (fun p : S × S => dist (F 0 p.1) (F ⟨1, by omega⟩ p.2)) :=
    ((hcont 0).comp continuous_fst).dist ((hcont ⟨1, by omega⟩).comp continuous_snd)
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (S × S)).Nonempty) hc.continuousOn
  let δ := dist (F 0 p.1) (F ⟨1, by omega⟩ p.2)
  have hδ : 0 ≤ δ := dist_nonneg
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp
    (isCompact_univ : IsCompact (Set.univ : Set S)).isBounded
  have hdiam : ∀ x y : S, dist x y ≤ D := fun x y => hD (Set.mem_univ x) (Set.mem_univ y)
  have hbridge : ∀ i : Fin n, ∃ a b, dist (F i.castSucc a) (F i.succ b) ≤ δ := by
    intro i
    exact ⟨p.1, p.2, (hgap i p.1 p.2).le⟩
  refine ⟨δ, hδ, ⟨p.1, p.2, rfl⟩, ?_, ?_⟩
  · intro a b
    exact hmin (Set.mem_univ (a, b))
  · intro τ hτ x y
    exact short_chains F hr0 hr1 hδ hdiam hcontract hcover hbridge hτ x y


/-- In a compact metric space, arbitrarily fine finite chains force
connectedness. The proof uses the attained positive distance between two
hypothetical closed pieces and follows the finite chain across that gap. -/
theorem connectedSpace_of_arbitrarily_short_chains {T : Type*} [MetricSpace T]
    [CompactSpace T] [Nonempty T]
    (hchain : ∀ ε : ℝ, 0 < ε → ∀ x y : T,
      Relation.ReflTransGen (fun a b : T => dist a b < ε) x y) : ConnectedSpace T := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨Set.univ_nonempty, ?_⟩
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv hcover hxu hyv
  obtain ⟨x, _, hx⟩ := hxu
  obtain ⟨y, _, hy⟩ := hyv
  by_contra hnone
  obtain ⟨p, hp, hmin⟩ := (hu.isCompact.prod hv.isCompact).exists_isMinOn
    (show (u ×ˢ v).Nonempty from ⟨(x, y), hx, hy⟩) continuous_dist.continuousOn
  have hpne : p.1 ≠ p.2 := by
    intro he
    apply hnone
    exact ⟨p.1, Set.mem_univ _, hp.1, he ▸ hp.2⟩
  have hδ : 0 < dist p.1 p.2 := dist_pos.mpr hpne
  have hstay {a b : T} (ha : a ∈ u) (hab : dist a b < dist p.1 p.2) : b ∈ u := by
    rcases hcover (Set.mem_univ b) with hb | hb
    · exact hb
    · have hbound : dist p.1 p.2 ≤ dist a b :=
        hmin (show (a, b) ∈ u ×ˢ v from ⟨ha, hb⟩)
      exact False.elim (not_lt_of_ge hbound hab)
  have hxy := hchain (dist p.1 p.2) hδ x y
  have hpres : ∀ {a b : T},
      Relation.ReflTransGen (fun c d : T => dist c d < dist p.1 p.2) a b →
      a ∈ u → b ∈ u := by
    intro a b hc ha
    induction hc with
    | refl => exact ha
    | tail _ hab ih => exact hstay ih hab
  have hyu : y ∈ u := hpres hxy hx
  exact hnone ⟨y, Set.mem_univ _, hyu, hy⟩

/-- A compact ordered contraction system with overlapping consecutive pieces
is connected. Thus the short-chain argument also proves the connectedness
criterion needed after the crossing contradiction gives zero adjacent gap. -/
theorem connectedSpace_of_zero_adjacent_gap {T : Type*} [MetricSpace T]
    [CompactSpace T] [Nonempty T] {n : ℕ} (F : Fin (n + 1) → T → T) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : ∀ i x y, dist (F i x) (F i y) ≤ r * dist x y)
    (hcover : ∀ x : T, ∃ i y, F i y = x)
    (hbridge : ∀ i : Fin n, ∃ a b, dist (F i.castSucc a) (F i.succ b) ≤ 0) :
    ConnectedSpace T := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp
    (isCompact_univ : IsCompact (Set.univ : Set T)).isBounded
  have hdiam : ∀ x y : T, dist x y ≤ D := fun x y => hD (Set.mem_univ x) (Set.mem_univ y)
  apply connectedSpace_of_arbitrarily_short_chains
  intro ε hε x y
  simpa only [zero_add] using short_chains F hr0 hr1 (le_refl 0)
    hdiam hcontract hcover hbridge hε x y

end ArithmeticTopology.ShortChains

#print axioms ArithmeticTopology.ShortChains.chainLE_symm
#print axioms ArithmeticTopology.ShortChains.chainLE_mono
#print axioms ArithmeticTopology.ShortChains.chainLE_map
#print axioms ArithmeticTopology.ShortChains.chainLE_across_ordered_pieces
#print axioms ArithmeticTopology.ShortChains.contraction_step_bound
#print axioms ArithmeticTopology.ShortChains.finite_depth_chains
#print axioms ArithmeticTopology.ShortChains.short_chains
#print axioms ArithmeticTopology.ShortChains.compact_ordered_short_chains
#print axioms ArithmeticTopology.ShortChains.connectedSpace_of_arbitrarily_short_chains
#print axioms ArithmeticTopology.ShortChains.connectedSpace_of_zero_adjacent_gap
