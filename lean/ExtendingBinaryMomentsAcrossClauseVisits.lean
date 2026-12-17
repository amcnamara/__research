import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Hom.Basic

/-! The coefficient witness uses signed local marginals with values in
an additive space of characteristic two. The product of all atoms need
not have a global point in the support of the given marginals. -/

namespace ClauseVisits
open Finset
variable {I R M : Type*} [DecidableEq I] [AddCommMonoid R] [AddCommMonoid M]

theorem powersetTwice (two : ∀ x : R, x + x = 0) (s : Finset I) (f : Finset I → R) :
    (∑ a ∈ s.powerset, ∑ t ∈ a.powerset, f t) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have h : (∑ a ∈ s.powerset, ∑ t ∈ (insert i a).powerset, f t) =
        (∑ a ∈ s.powerset, ∑ t ∈ a.powerset, f t) +
        ∑ a ∈ s.powerset, ∑ t ∈ a.powerset, f (insert i t) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a ha =>
        sum_powerset_insert (fun h => hi (mem_powerset.mp ha h)) f
    rw [h, ← add_assoc, two, zero_add]
    exact ih (fun a => f (insert i a))

variable {A : I → Type*}
def localAt (s : Finset I) (f : (∀ i, A i) → R) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def cut (b x : ∀ i, A i) (s : Finset I) (i : I) : A i :=
  if i ∈ s then x i else b i

def part (b : ∀ i, A i) (f : (∀ i, A i) → R) (s : Finset I) (x : ∀ i, A i) : R :=
  ∑ t ∈ s.powerset, f (cut b x t)

theorem partLocal (b : ∀ i, A i) (f : (∀ i, A i) → R) (s : Finset I) :
    localAt s (part b f s) := by
  intro x y eq
  apply sum_congr rfl
  intro t ht
  apply congrArg f
  funext i
  by_cases h : i ∈ t
  · simp only [cut, if_pos h, eq i (mem_powerset.mp ht h)]
  · simp only [cut, if_neg h]

theorem partZero (two : ∀ x : R, x + x = 0) (b : ∀ i, A i)
    {f : (∀ i, A i) → R} {s a : Finset I} (localF : localAt s f) (miss : ¬ a ⊆ s) :
    part b f a = 0 := by
  obtain ⟨i, hi, out⟩ := Finset.not_subset.mp miss
  funext x
  change (∑ t ∈ a.powerset, f (cut b x t)) = 0
  rw [← insert_erase hi, sum_powerset_insert (not_mem_erase i a)]
  have h : ∀ t, f (cut b x (insert i t)) = f (cut b x t) := by
    intro t
    apply localF
    intro j hj
    have e : j ≠ i := fun he => out (he ▸ hj)
    simp [cut, e]
  simp_rw [h]
  apply two

theorem extend (two : ∀ x : R, x + x = 0) (b : ∀ i, A i)
    (weights : Finset I → (((∀ i, A i) → R) →+ M))
    (U s : Finset I) (small : s ⊆ U)
    (coherent : ∀ a ⊆ s, ∀ f, localAt a f → weights a f = weights s f)
    {f : (∀ i, A i) → R} (localF : localAt s f) :
    (∑ a ∈ U.powerset, weights a (part b f a)) = weights s f := by
  have h : (∑ a ∈ s.powerset, part b f a) = f := by
    funext x
    rw [sum_apply]
    exact (powersetTwice two s (fun t => f (cut b x t))).trans
      (localF _ _ fun i hi => if_pos hi)
  calc
    _ = ∑ a ∈ s.powerset, weights a (part b f a) := by
      symm
      apply sum_subset (powerset_mono.mpr small)
      intro a _ ha
      rw [partZero two b localF (mt mem_powerset.mpr ha), map_zero]
    _ = ∑ a ∈ s.powerset, weights s (part b f a) :=
      sum_congr rfl fun a ha => coherent a (mem_powerset.mp ha) _ (partLocal b f a)
    _ = _ := by rw [← map_sum, h]

-- In each word which has a constant visit pattern, add the sum of
-- all assignments to the dummy bits. The constant term cancels and
-- every function insensitive to one dummy bit has unchanged value.
theorem cancelDummy (two : ∀ x : R, x + x = 0) (s : Finset I)
    (f : Finset I → R) (i : I) (hi : i ∈ s)
    (invisible : ∀ a ∈ (s.erase i).powerset, f a = f (insert i a)) :
    ∑ a ∈ s.powerset, f a = 0 := by
  rw [← insert_erase hi, sum_powerset_insert (not_mem_erase i s)]
  rw [sum_congr rfl invisible]
  apply two

-- Logical values u at adjacent visits i,j. One track changes by
-- a_i - a_j and the other by its negative. The name coordinate
-- equation determines the entire track from any one strict change.
theorem pinned {n : ℕ} (a b : ℕ → ℕ) (ba : ∀ i, a i ≤ 1) (bb : ∀ i, b i ≤ 1)
    (eq : ∀ i, a (i+1) + b i = b (i+1) + a i)
    (gap : a n ≠ a (n+1)) : ∀ i, a i = b i := by
  have h : ∀ i, a i + b 0 = b i + a 0 := by
    intro i
    induction i with
    | zero => omega
    | succ t ih => have := eq t; omega
  have initial : a 0 = b 0 := by
    have := h n
    have := h (n+1)
    have := ba n
    have := ba (n+1)
    have := bb n
    have := bb (n+1)
    omega
  intro i
  have := h i
  omega

#print axioms extend
#print axioms cancelDummy
#print axioms pinned
end ClauseVisits
