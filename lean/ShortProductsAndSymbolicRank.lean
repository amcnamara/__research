import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

/-!
A degree-truncated product transfers a scalar rank bound to a collection
of operators which need not commute away from the starting subspace.

Entries of the two factors are grouped by time. The composition from
input j to the selected output i is the truncated coefficient convolution
at degree a+i-j. When j<i this degree exceeds a so the block vanishes.
The diagonal is the same injection at all times.
-/

noncomputable section
open Module Finset

namespace ShortProductsAndSymbolicRank

variable {K A M B : Type} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
  [AddCommGroup B] [Module K B] {h q : ℕ}

/-- This is the whole first map on time-indexed vectors. -/
def first (P : Fin q → Fin h → A →ₗ[K] M) : (Fin h → A) →ₗ[K] (Fin q → M) where
  toFun x := fun l => ∑ j, P l j (x j)
  map_add' x y := by ext l; simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by ext l; simp [Finset.smul_sum]

theorem inject (P : Fin q → Fin h → A →ₗ[K] M)
    (Q : Fin h → Fin q → M →ₗ[K] B) (diag : A →ₗ[K] B) (ok : Function.Injective diag)
    (block : ∀ (i j : Fin h), j ≤ i → ∀ u : A,
      (∑ l, Q i l (P l j u)) = if i = j then diag u else 0) :
    Function.Injective (first P) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra ne
  let s := univ.filter (fun i => x i ≠ 0)
  have active : s.Nonempty := by
    by_contra he
    apply ne
    funext i
    by_contra hi
    exact he ⟨i, by simpa [s] using hi⟩
  let i := s.max' active
  have top : x i ≠ 0 := (mem_filter.mp (s.max'_mem active)).2
  have z : ∑ j, ∑ l, Q i l (P l j (x j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← map_sum]
    have e : ∑ j, P l j (x j) = 0 := congrFun hx l
    rw [e, map_zero]
  rw [Finset.sum_eq_single i] at z
  · rw [block i i le_rfl, if_pos rfl] at z
    exact top (ok (z.trans (map_zero diag).symm))
  · intro j _ hj
    by_cases h : x j = 0
    · simp [h]
    have hs : j ∈ s := by simp [s,h]
    rw [block i j (le_max' s j hs), if_neg (Ne.symm hj)]
  · simp

abbrev TensorRows (w a : ℕ) (U : Type) := (Fin a → Fin w) → U

variable {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [FiniteDimensional K U] [FiniteDimensional K V] {w r a : ℕ}

theorem chargeSpace [FiniteDimensional K A] [FiniteDimensional K M]
    (P : Fin q → Fin h → A →ₗ[K] M)
    (Q : Fin h → Fin q → M →ₗ[K] B)
    (diag : A →ₗ[K] B) (ok : Function.Injective diag)
    (block : ∀ (i j : Fin h), j ≤ i → ∀ u : A,
      (∑ l, Q i l (P l j u)) = if i = j then diag u else 0) :
    h * finrank K A ≤ q * finrank K M := by
  have le := LinearMap.finrank_le_finrank_of_injective (inject P Q diag ok block)
  simpa [finrank_pi_fintype] using le

/-- Use exactly a input slots and 2a intermediate slots. No commutation
is assumed for the two streams of operators. Only the coefficient sums
at degrees a through 2a-1 are used. -/
theorem truncatedSpace [FiniteDimensional K A] [FiniteDimensional K M]
    (P : ℕ → A →ₗ[K] M)
    (Q : ℕ → M →ₗ[K] B)
    (diag : A →ₗ[K] B) (ok : Function.Injective diag)
    (coeff : ∀ d, a ≤ d → d < 2*a → ∀ u,
      (∑ k ∈ range (d+1), Q (d-k) (P k u)) = if d=a then diag u else 0) :
    a * finrank K A ≤ 2*a * finrank K M := by
  let e := fun (l : Fin (2*a)) (j : Fin a) =>
    if j.val ≤ l.val then P (l.val-j.val) else 0
  let f := fun (i : Fin a) (l : Fin (2*a)) =>
    if l.val ≤ a+i.val then Q (a+i.val-l.val) else 0
  apply chargeSpace e f diag ok
  intro i j h u
  let d := a+i.val-j.val
  have hd : a ≤ d := by unfold d; omega
  have he : d < 2*a := by unfold d; omega
  have heq : d = a ↔ i = j := by unfold d; omega
  have c := coeff d hd he u
  rw [if_congr heq rfl rfl] at c
  let s := univ.filter (fun l : Fin (2*a) => j.val ≤ l.val ∧ l.val ≤ a+i.val)
  rw [← c, ← sum_subset (show s ⊆ univ from subset_univ _) ?_]
  · apply sum_bij (fun l _ => l.val-j.val)
    · intro l hl
      have hx := (mem_filter.mp hl).2
      simp only [mem_range]
      unfold d
      omega
    · intro l hl k hk h
      have hx := (mem_filter.mp hl).2
      have hy := (mem_filter.mp hk).2
      omega
    · intro b hb
      have hb' : b < a+i.val-j.val+1 := mem_range.mp hb
      refine ⟨⟨b+j.val,by omega⟩,?_,by simp⟩
      simp [s]
      omega
    · intro l hl
      have hx := (mem_filter.mp hl).2
      have hy : d-(l.val-j.val) = a+i.val-l.val := by unfold d; omega
      simp [e,f,hx.1,hx.2,hy]
  · intro l _ hl
    by_cases x : j.val ≤ l.val
    · have no : ¬l.val ≤ a+i.val := fun y => hl (mem_filter.mpr ⟨mem_univ _,x,y⟩)
      simp [f,no]
    · simp [e,x]

theorem truncated
    (P : ℕ → TensorRows w a U →ₗ[K] TensorRows r a V)
    (Q : ℕ → TensorRows r a V →ₗ[K] B)
    (diag : TensorRows w a U →ₗ[K] B) (ok : Function.Injective diag)
    (coeff : ∀ d, a ≤ d → d < 2*a → ∀ u,
      (∑ k ∈ range (d+1), Q (d-k) (P k u)) = if d=a then diag u else 0) :
    a * (w^a * finrank K U) ≤ 2*a * (r^a * finrank K V) := by
  have le := truncatedSpace P Q diag ok coeff
  simpa [TensorRows, finrank_pi_fintype, Fintype.card_fun] using le

#print axioms truncatedSpace
#print axioms truncated
end ShortProductsAndSymbolicRank
