import ArithmeticTopology.BernsteinCertificate
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace ArithmeticTopology.ArbitraryBoxBernstein
open scoped BigOperators
open BernsteinCertificate

def TensorWeight {r:ℕ} (m:Fin r→ℕ) (a:(j:Fin r)→Fin (m j+1)) (t:Fin r→ℝ) : ℝ :=
  ∏j:Fin r,weight (m j) (a j) (t j)

def Expansion {r:ℕ} (m:Fin r→ℕ) (d:ℕ)
    (b:Fin (d+1)→((j:Fin r)→Fin (m j+1))→ℚ) (s:ℝ) (t:Fin r→ℝ) : ℝ :=
  ∑k:Fin (d+1),s^k.val * ∑a:((j:Fin r)→Fin (m j+1)),(b k a:ℝ)*TensorWeight m a t

theorem tensor_nonneg {r:ℕ} {m:Fin r→ℕ} {a:(j:Fin r)→Fin (m j+1)} {t:Fin r→ℝ}
    (ht:∀j,0≤t j ∧ t j≤1) : 0≤TensorWeight m a t := by
  exact Finset.prod_nonneg fun j _=>weight_nonneg _ _ _ (ht j).1 (ht j).2

theorem tensor_positive_some {r:ℕ} (m:Fin r→ℕ) (t:Fin r→ℝ) :
    ∃a:((j:Fin r)→Fin (m j+1)),0<TensorWeight m a t := by
  have H:∀j,∃i:Fin (m j+1),0<weight (m j) i (t j):=by
    intro j
    by_contra hn
    have hall:∀i:Fin (m j+1),weight (m j) i (t j)≤0:=by
      intro i
      exact le_of_not_gt (fun hi=>hn ⟨i,hi⟩)
    have hs:=Finset.sum_nonpos (s:=Finset.univ) (fun i _=>hall i)
    rw [weight_sum] at hs
    norm_num at hs
  choose a ha using H
  exact ⟨a,Finset.prod_pos (fun j _=>ha j)⟩

/-- The manuscript's half-line times box positivity lemma for arbitrarily many
box variables, with no bound on their degrees. -/
theorem expansion_positive {r:ℕ} (m:Fin r→ℕ) (d:ℕ)
    (b:Fin (d+1)→((j:Fin r)→Fin (m j+1))→ℚ)
    (hb:∀k a,0≤b k a) (hb0:∀a,0<b 0 a)
    {s:ℝ} (hs:0≤s) {t:Fin r→ℝ} (ht:∀j,0≤t j ∧ t j≤1) :
    0<Expansion m d b s t := by
  have termnonneg (k:Fin (d+1)) (a:((j:Fin r)→Fin (m j+1))) :
      0≤(b k a:ℝ)*TensorWeight m a t :=
    mul_nonneg (by exact_mod_cast hb k a) (tensor_nonneg ht)
  obtain ⟨a,ha⟩:=tensor_positive_some m t
  have hc:0<(b 0 a:ℝ)*TensorWeight m a t:=mul_pos (by exact_mod_cast hb0 a) ha
  have hsum:0<∑a:((j:Fin r)→Fin (m j+1)),(b 0 a:ℝ)*TensorWeight m a t:=
    hc.trans_le (Finset.single_le_sum (fun a _=>termnonneg 0 a) (Finset.mem_univ a))
  have hterms (k:Fin (d+1)) : 0≤s^k.val * ∑a:((j:Fin r)→Fin (m j+1)),(b k a:ℝ)*TensorWeight m a t:=
    mul_nonneg (pow_nonneg hs _) (Finset.sum_nonneg (fun a _=>termnonneg k a))
  have h0:0<s^(0:Fin (d+1)).val * ∑a:((j:Fin r)→Fin (m j+1)),(b 0 a:ℝ)*TensorWeight m a t:=by
    simpa using hsum
  exact h0.trans_le (Finset.single_le_sum (fun k _=>hterms k) (Finset.mem_univ 0))

theorem halfline_box_positive {r:ℕ} (m:Fin r→ℕ) (d:ℕ)
    (b:Fin (d+1)→((j:Fin r)→Fin (m j+1))→ℚ)
    (P:ℝ→(Fin r→ℝ)→ℝ) (q0:ℝ)
    (identity:∀s t,P (q0+s) t=Expansion m d b s t)
    (hb:∀k a,0≤b k a) (hb0:∀a,0<b 0 a)
    {q:ℝ} (hq:q0≤q) {t:Fin r→ℝ} (ht:∀j,0≤t j ∧ t j≤1) : 0<P q t := by
  have hi:=identity (q-q0) t
  rw [add_sub_cancel] at hi
  rw [hi]
  exact expansion_positive m d b hb hb0 (sub_nonneg.mpr hq) ht

end ArithmeticTopology.ArbitraryBoxBernstein
#print axioms ArithmeticTopology.ArbitraryBoxBernstein.halfline_box_positive
