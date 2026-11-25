import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Degree-bounded polynomial calculus. Each node represents an ordinary
polynomial over the coefficient field, before taking any quotient by the
generators. Addition and scalar multiplication implement field linear
combination. The only nonconstant multiplication rule uses one variable. -/
namespace PhysicalPnp.TernaryGridPC

open MvPolynomial

abbrev Scalar := ZMod 3
abbrev Poly (V : Type*) := MvPolynomial V Scalar

inductive Derives {V : Type*} (axiomSet : Poly V → Prop) (d : ℕ) : Poly V → Prop
  | initial {p} (given : axiomSet p) (cap : p.totalDegree ≤ d) : Derives axiomSet d p
  | add {p q} (hp : Derives axiomSet d p) (hq : Derives axiomSet d q) :
      Derives axiomSet d (p + q)
  | scale (a : Scalar) {p} (hp : Derives axiomSet d p) :
      Derives axiomSet d (C a * p)
  | variableMul (v : V) {p} (hp : Derives axiomSet d p)
      (cap : (X v * p).totalDegree ≤ d) : Derives axiomSet d (X v * p)

namespace Derives

variable {V : Type*} {A : Poly V → Prop} {d : ℕ} {p q : Poly V}

theorem degree (h : Derives A d p) : p.totalDegree ≤ d := by
  induction h with
  | initial _ cap | variableMul _ _ cap _ => exact cap
  | add _ _ hp hq => exact (totalDegree_add ..).trans (max_le hp hq)
  | scale a h ih => exact (totalDegree_mul ..).trans (by simpa using ih)

theorem weaken (h : Derives A d p) {e : ℕ} (le : d ≤ e) : Derives A e p := by
  induction h with
  | initial given cap => exact .initial given (cap.trans le)
  | add _ _ hp hq => exact .add hp hq
  | scale a _ hp => exact .scale a hp
  | variableMul v _ cap hp => exact .variableMul v hp (cap.trans le)

theorem sub (hp : Derives A d p) (hq : Derives A d q) : Derives A d (p - q) := by
  simpa [sub_eq_add_neg] using hp.add (hq.scale (-1))

theorem linear (a b : Scalar) (hp : Derives A d p) (hq : Derives A d q) :
    Derives A d (C a * p + C b * q) := (hp.scale a).add (hq.scale b)

theorem sound (h : Derives A d p) (x : V → Scalar) (model : ∀ q, A q → eval x q = 0) :
    eval x p = 0 := by
  induction h with
  | initial given _ => exact model _ given
  | add _ _ hp hq => simp [hp, hq]
  | scale _ _ hp => simp [hp]
  | variableMul _ _ _ hp => simp [hp]

end Derives

theorem substitution_degree {V W : Type*} (g : V → Poly W)
    (linear : ∀ v, (g v).totalDegree ≤ 1) (p : Poly V) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul ..).trans ?_
  change (C _ : Poly W).totalDegree + (∏ i ∈ m.support, (g i) ^ m i).totalDegree ≤ _
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod ..).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (m i) (linear i))

/-- Multiplication by a formal variable raises the degree of every nonzero
polynomial by one, before any field or Boolean equations are applied. -/
theorem degree_variableMul {V : Type*} (v : V) (p : Poly V) (hp : p ≠ 0) :
    (X v * p).totalDegree = 1 + p.totalDegree := by
  classical
  apply le_antisymm ((totalDegree_mul ..).trans (by simp))
  obtain ⟨m, hm, top⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr hp)
    (fun e => (Finsupp.toMultiset e).card)
  have hm' : Finsupp.single v 1 + m ∈ (X v * p).support := by
    rw [mem_support_iff, coeff_X_mul]
    exact mem_support_iff.mp hm
  rw [totalDegree_eq p, top, totalDegree_eq (X v * p)]
  have bound := Finset.le_sup (f := fun e => (Finsupp.toMultiset e).card) hm'
  simpa only [Finsupp.toMultiset_add, Finsupp.toMultiset_single,
    one_nsmul, Multiset.card_add, Multiset.card_singleton] using bound

abbrev Refutes {V : Type*} (A : Poly V → Prop) (d : ℕ) := Derives A d 1

end PhysicalPnp.TernaryGridPC
