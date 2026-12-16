import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! Every bit of the word makes two disjoint groups available. A map of
a single word to a second is tested only in the forward direction. -/
namespace MirroredActivationCapacities
variable {m : ℕ}

def atWord (x : Fin m → Bool) (z : Fin m × Bool) : ℕ :=
  let low := 2*z.1.val + (x z.1).toNat
  if z.2 then 4*m-1-low else low

theorem total (x : Fin m → Bool) :
    (∑ z, atWord x z) = m * (4*m-1) := by
  have pair (i : Fin m) : (∑ b : Bool, atWord x (i,b)) = 4*m-1 := by
    rw [Fintype.sum_bool]
    simp only [atWord, Bool.false_eq_true, if_false, if_true]
    cases x i <;> simp <;> omega
  rw [Fintype.sum_prod_type]
  simp only [pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
             Nat.cast_id]

theorem recover {x y : Fin m → Bool} (f : (Fin m × Bool) → (Fin m × Bool))
    (hinj : Function.Injective f)
    (h : ∀ i, atWord x i ≤ atWord y (f i)) : x = y := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have tot : (∑ i, atWord x i) = ∑ i, atWord y (f i) := by
    rw [show (∑ i, atWord y (f i)) = ∑ i, atWord y i from e.sum_comp (atWord y),
        total,total]
  have ht : ∀ i ∈ Finset.univ, atWord x i = atWord y (f i) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ => h i).mp tot
  funext i
  have eq := ht (i,false) (Finset.mem_univ _)
  obtain ⟨j,b,hj⟩ : ∃ j b, f (i,false) = (j,b) := ⟨_,_,rfl⟩
  rw [hj] at eq
  unfold atWord at eq
  have ij : i.val = j.val := by
    cases b <;> cases hx : x i <;> cases hy : y j <;> simp [hx,hy] at eq <;> omega
  have he : i=j := Fin.ext ij
  subst j
  cases b <;> cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at eq ⊢ <;> omega

/-- If the projected dimensions fit in their target groups, and two
distinct sources cannot both fit in one, strict margins give the recovery.
The dimensions consumed by other outputs have already been subtracted. -/
theorem ranked {x y : Fin m → Bool} (f : (Fin m × Bool) → (Fin m × Bool))
    (L U : ℕ → ℕ) (fit : ∀ i, L (atWord x i) ≤ U (atWord y (f i)))
    (together : ∀ i j, i ≠ j → f i = f j →
      L (atWord x i) + L (atWord x j) ≤ U (atWord y (f i)))
    (apart : ∀ i j k, U (atWord y k) < L (atWord x i) + L (atWord x j))
    (strict : ∀ i j, atWord y j < atWord x i → U (atWord y j) < L (atWord x i)) :
    x=y := by
  apply recover f
  · intro i j e
    by_contra neq
    exact (Nat.not_le_of_lt (apart i j (f i))) (together i j neq e)
  · intro i
    by_contra rev
    exact (Nat.not_le_of_lt (strict i (f i) (Nat.lt_of_not_ge rev))) (fit i)

#print axioms total
#print axioms recover
#print axioms ranked
end MirroredActivationCapacities
