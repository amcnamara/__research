import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/- Two distinct interpolations. At a nonzero guard, the low layers
   constrain only a few copies of that guard. After restoring every
   vertex test, use the cost of the guard mask to return to zero. -/
namespace ReturningEarlierEquations
open Finset MvPolynomial

variable {α K : Type} [DecidableEq α] [Field K]

def onSet (K : Type) [Field K] (s : Finset α) : α → K :=
  fun i => if i ∈ s then 1 else 0

theorem cancel (s : Finset α) (p : MvPolynomial α K)
    (small : p.totalDegree < s.card) :
    (∑ t ∈ s.powerset, (-1 : K)^t.card * eval (onSet K t) p) = 0 := by
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  have bound : d.support.card ≤ d.sum (fun _ n => n) := by
    calc
      _ = ∑ _ ∈ d.support, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  obtain ⟨i, hi, hout⟩ : ∃ i ∈ s, i ∉ d.support := by
    by_contra! H
    exact (Nat.not_le_of_lt small) ((Finset.card_le_card H).trans
      (bound.trans (le_totalDegree hd)))
  conv_lhs => arg 1; rw [← Finset.insert_erase hi]
  rw [sum_powerset_insert (not_mem_erase i s), ← sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hnot : i ∉ t := fun a => (not_mem_erase i s) (mem_powerset.mp ht a)
  have same : d.prod (fun n e => onSet K (insert i t) n ^ e) =
      d.prod (fun n e => onSet K t n ^ e) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hout (h ▸ hj)
    simp [onSet, hji]
  rw [eval_monomial, eval_monomial, same, card_insert_of_not_mem hnot, pow_succ]
  simp

theorem lowLayers (p : MvPolynomial α K) (w : ℕ) (hd : p.totalDegree ≤ w)
    (hz : ∀ t : Finset α, t.card ≤ w → eval (onSet K t) p = 0) (s : Finset α) :
    eval (onSet K s) p = 0 := by
  induction' s using Finset.strongInductionOn with s ih
  by_cases h : s.card ≤ w
  · exact hz s h
  have q := cancel s p (by omega)
  rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))] at q
  · exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ (by simp))
  · intro a ha hn
    have lt : a ⊂ s := (mem_powerset.mp ha).ssubset_of_ne hn
    rw [ih a lt, mul_zero]

theorem atOrigin [Fintype α] (p : MvPolynomial α K)
    (hd : p.totalDegree < Fintype.card α)
    (hz : ∀ t : Finset α, t ≠ ∅ → eval (onSet K t) p = 0) :
    eval (0 : α → K) p = 0 := by
  have q := cancel Finset.univ p (by simpa)
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at q
  · have h0 : onSet K (∅ : Finset α) = 0 := by ext; simp [onSet]
    simpa [h0] using q
  · intro a _ ha
    rw [hz a ha, mul_zero]

abbrev P (α : Type) := MvPolynomial α (ZMod 3)

theorem restore {β ι : Type} [DecidableEq β] [Fintype α]
    (q : P α) (rows : ι → P α) (S : Finset ι) (w : ℕ)
    (budget : q.totalDegree + 2*S.card < Fintype.card α)
    (linear : ∀ i ∈ S, (rows i).totalDegree ≤ 1)
    (copies : ∀ u : Finset α, u ≠ ∅ →
        (∀ i ∈ S, eval (onSet (ZMod 3) u) (rows i) = 0) →
        ∃ (g : P β) (all : Finset β), g.totalDegree ≤ w ∧
          eval (onSet (ZMod 3) all) g = eval (onSet (ZMod 3) u) q ∧
          (∀ t : Finset β, t.card ≤ w → eval (onSet (ZMod 3) t) g = 0))
    (h0 : ∀ i ∈ S, eval 0 (rows i) = 0) :
    eval 0 q = 0 := by
  classical
  let f : ι → P α := fun i => 1 - (rows i)^2
  have hd (T : Finset ι) (h : T ⊆ S) :
      (∏ i ∈ T, f i).totalDegree ≤ 2*T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi, card_insert_of_not_mem hi]
      have a := ih (Subset.trans (subset_insert i t) h)
      have b := linear i (h (mem_insert_self i t))
      have c : (f i).totalDegree ≤ 2 := by
        apply (totalDegree_sub ..).trans
        rw [totalDegree_one]
        exact max_le (by decide) ((totalDegree_pow ..).trans (by omega))
      apply (totalDegree_mul ..).trans
      omega
  have hz : eval 0 (q * ∏ i ∈ S, f i) = 0 := by
    apply atOrigin
    · exact lt_of_le_of_lt ((totalDegree_mul ..).trans
        (Nat.add_le_add_left (hd S (Subset.refl S)) _)) budget
    intro t ht
    rw [map_mul]
    by_cases H : ∀ i ∈ S, eval (onSet (ZMod 3) t) (rows i) = 0
    · obtain ⟨g,all,hg,eq,z⟩ := copies t ht H
      rw [← eq, lowLayers g w hg z, zero_mul]
    · push_neg at H
      obtain ⟨i, hi, h⟩ := H
      have e : eval (onSet (ZMod 3) t) (f i) = 0 := by
        have r : ∀ x : ZMod 3, x ≠ 0 → 1 - x^2 = 0 := by decide
        simpa [f] using r _ h
      rw [map_prod, prod_eq_zero hi e, mul_zero]
  rw [map_mul, map_prod] at hz
  have hv : ∀ i ∈ S, eval 0 (f i) = 1 := by
    intro i hi
    change eval 0 (1 - (rows i)^2) = 1
    rw [map_sub, map_one, map_pow, h0 i hi]
    simp
  rwa [prod_eq_one hv, mul_one] at hz

#print axioms cancel
#print axioms lowLayers
#print axioms atOrigin
#print axioms restore
end ReturningEarlierEquations
