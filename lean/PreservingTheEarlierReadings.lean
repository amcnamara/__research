import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/- After the guards required by a raw record have been frozen, the other
   guards can change independently. Compare OmittedPigeons.omission for
   linear reports. We also allow polynomials on the whole signed word. -/
open MvPolynomial Finset
namespace PreservingTheEarlierReadings

abbrev K := ZMod 3
abbrev Poly (α : Type) := MvPolynomial α K
variable {α β I J : Type}

theorem substitution (g : β → Poly α) (f : Poly β) (k : ℕ)
    (hg : ∀ j, (g j).totalDegree ≤ k) :
    (bind₁ g f).totalDegree ≤ k * f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (Nat.mul_le_mul_left k (le_totalDegree hd))
  unfold Finsupp.sum
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.mul_add]
    apply (totalDegree_mul ..).trans
    apply Nat.add_le_add _ ih
    apply (totalDegree_pow ..).trans
    rw [Nat.mul_comm k]
    exact Nat.mul_le_mul_left _ (hg i)

theorem value (g : β → Poly α) (f : Poly β) (x : α → K) :
    eval x (bind₁ g f) = eval (fun i => eval x (g i)) f :=
  eval₂Hom_bind₁ (RingHom.id _) _ _ _

variable [Fintype α] [Fintype I] [Fintype J]

theorem preserve (f : I → Poly α)
    (budget : 2 * (∑ i, (f i).totalDegree) < Fintype.card α) :
    ∃ u : α → K, u ≠ 0 ∧ (∀ j, u j = 0 ∨ u j = 1) ∧
      ∀ i, eval u (f i) = eval 0 (f i) := by
  classical
  let sq : α → Poly α := fun i => X i ^ 2
  let P : I → Poly α := fun i => bind₁ sq (f i) - C (eval 0 (f i))
  have hd : ∑ i, (P i).totalDegree < Fintype.card α := by
    apply lt_of_le_of_lt _ budget
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (totalDegree_sub ..).trans
    rw [totalDegree_C, max_eq_left (Nat.zero_le _)]
    exact substitution _ _ _ (fun j => (totalDegree_X_pow ..).le)
  have test (x : α → K) (i : I) :
      eval x (P i) = 0 ↔ eval (fun j => x j ^ 2) (f i) = eval 0 (f i) := by
    simp [P, value, sq, sub_eq_zero]
  let R := {x : α → K // ∀ i, eval x (P i) = 0}
  let start : R := ⟨0, by intro i; rw [test]; simp⟩
  have many : 3 ∣ Fintype.card R := char_dvd_card_solutions_of_fintype_sum_lt 3 hd
  have hp : 0 < Fintype.card R := @Fintype.card_pos _ _ ⟨start⟩
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd hp many)) start
  refine ⟨fun j => x.val j ^ 2, ?_, ?_, fun i => (test _ _).mp (x.property i)⟩
  · intro he
    apply hx
    apply Subtype.ext
    funext j
    have hj : x.val j ^ 2 = 0 := congrFun he j
    exact pow_eq_zero hj
  · intro j
    have h : ∀ b : K, b ^ 2 = 0 ∨ b ^ 2 = 1 := by decide
    exact h _

theorem preserveOnWord (word : β → Poly α)
    (scope : ∀ j, (word j).totalDegree ≤ 2) (tests : I → Poly β)
    (readings : J → Poly α)
    (budget : 2 * (2 * (∑ i, (tests i).totalDegree) +
                   (∑ j, (readings j).totalDegree)) < Fintype.card α) :
    ∃ u : α → K, u ≠ 0 ∧ (∀ j, u j = 0 ∨ u j = 1) ∧
    (∀ i, eval (fun b => eval u (word b)) (tests i) =
          eval (fun b => eval 0 (word b)) (tests i)) ∧
    ∀ j, eval u (readings j) = eval 0 (readings j) := by
  let p : I ⊕ J → Poly α := Sum.elim (fun i => bind₁ word (tests i)) readings
  have lower : 2 * (∑ i, (p i).totalDegree) < Fintype.card α := by
    apply lt_of_le_of_lt _ budget
    apply Nat.mul_le_mul_left
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    exact Nat.add_le_add (Finset.sum_le_sum fun i _ => substitution word (tests i) 2 scope)
      (Nat.le_refl _)
  obtain ⟨u,hu,hbit,he⟩ := preserve p lower
  refine ⟨u,hu,hbit,?_,fun j => he (.inr j)⟩
  intro i
  simpa only [p, Sum.elim_inl, value] using he (.inl i)

#print axioms substitution
#print axioms preserve
#print axioms preserveOnWord
end PreservingTheEarlierReadings
