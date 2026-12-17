import Mathlib.Tactic

/-! Cancellation on every exposed mask under the same simultaneous choice of coefficients. -/
namespace AvoidingInterferenceFromDenseSigns
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]

def flip (u : I) (x : I → Bool) : I → Bool :=
  fun j => if j = u then !x j else x j

def bit (b : Bool) : ℤ := if b then -1 else 1

def mask (T : Finset I) (x : I → Bool) : ℤ :=
  ∏ j ∈ T, bit (x j)

omit [Fintype I] in
theorem change (u : I) (T : Finset I) (x : I → Bool) :
    mask T (flip u x) = if u ∈ T then -mask T x else mask T x := by
  unfold mask
  split
  next h =>
    rw [← mul_prod_erase _ _ h, ← mul_prod_erase _ (fun j => bit (x j)) h]
    have e : (∏ j ∈ T.erase u, bit (flip u x j)) = ∏ j ∈ T.erase u, bit (x j) := by
      apply prod_congr rfl
      intro j hj
      simp [flip, (mem_erase.mp hj).1]
    rw [e]
    simp only [flip, if_true]
    cases x u <;> simp [bit]
  next h =>
    apply prod_congr rfl
    intro j hj
    have ne : j ≠ u := by rintro rfl; contradiction
    simp [flip,ne]

theorem cancel (S T U : Finset I) (f : (I → Bool) → ℝ)
    (onS : ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y)
    (different : U \ S ≠ T \ S) :
    ∑ x, ((mask U x * mask T x : ℤ) : ℝ) * f x = 0 := by
  obtain ⟨u,h⟩ : ∃ u, ¬ (u ∈ U \ S ↔ u ∈ T \ S) := by
    by_contra! hn
    exact different (Finset.ext hn)
  simp only [mem_sdiff] at h
  have no : u ∉ S := by tauto
  have inv : Function.Involutive (flip u) := by
    intro x
    funext j
    by_cases e : j = u <;> simp [flip,e]
  let A (x : I → Bool) := ((mask U x * mask T x : ℤ) : ℝ) * f x
  have eq (x : I → Bool) : A (flip u x) = -A x := by
    have p : f (flip u x) = f x := by
      apply onS
      intro j hj
      have ne : j ≠ u := by rintro rfl; contradiction
      simp [flip,ne]
    dsimp only [A]
    rw [change,change,p]
    split <;> split <;> first | tauto | simp
  have z := Equiv.sum_comp (Function.Involutive.toPerm (flip u) inv) A
  change ∑ x, A (flip u x) = ∑ x, A x at z
  simp_rw [eq,sum_neg_distrib] at z
  change ∑ x, A x = 0
  linarith

/- An external part specifies the changed slot at every changed site. -/
omit [Fintype I] [DecidableEq I] in
theorem unique {J : Type}
    (s t v : J → I) (eq : ∀ j a, (t j = a ∧ s j ≠ a) ↔ (v j = a ∧ s j ≠ a)) :
    t = v := by
  classical
  funext j
  by_cases h : s j = t j
  · by_contra ne
    have p : s j ≠ v j := h.symm ▸ ne
    exact ne ((eq j (v j)).mpr ⟨rfl,p⟩).1
  · exact ((eq j (t j)).mp ⟨rfl,h⟩).1.symm

#print axioms unique
#print axioms cancel
end AvoidingInterferenceFromDenseSigns
