import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/- Unnormalized orthogonal projection of a parity to a report invariant
   under all shuffles inside identical reprint bins. -/
namespace UnlabelledMaskAgreement
open Finset

variable {V I L : Type*} [Fintype V] [Fintype I]
variable (χ : I → V → ℚ) (j : I) (report : V → L)
    (shuffle : I → V ≃ V)
    (fixed : ∀ i v, report (shuffle i v) = report v)
    (moves : ∀ i v, χ j (shuffle i v) = χ i v)

include shuffle fixed moves in
theorem invariantScore (f : L → ℚ) :
    (∑ v, f (report v) * (∑ i, χ i v)) =
      (Fintype.card I : ℚ) * ∑ v, f (report v) * χ j v := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have h (i : I) : (∑ v, f (report v) * χ i v) = ∑ v, f (report v) * χ j v := by
    rw [← Equiv.sum_comp (shuffle i) (fun v => f (report v) * χ j v)]
    simp_rw [fixed, moves]
  simp [h, ← Finset.mul_sum]

theorem projectedMass [DecidableEq I]
    (orth : ∀ i k, (∑ v, χ i v * χ k v) =
      if i = k then (Fintype.card V : ℚ) else 0) :
    (∑ v, (∑ i, χ i v)^2) =
      (Fintype.card I : ℚ) * (Fintype.card V : ℚ) := by
  simp_rw [pow_two, Finset.sum_mul]
  rw [sum_comm]
  have h (i : I) : (∑ v, χ i v * (∑ k, χ k v)) = (Fintype.card V : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    simp [orth]
  simp [h]

/- With all unordered pair sums granted, the bits left to query are
   orientations. This recursion permits a new choice of orientation to
   inspect at each node. -/
inductive Reader {A : Type*} : Nat → ((A → Bool) → ℚ) → Prop where
  | answer (d : Nat) (c : ℚ) : Reader d (fun _ => c)
  | query (d : Nat) (i : A) {l r : (A → Bool) → ℚ} :
      Reader d l → Reader d r →
      Reader (d+1) (fun x => if x i then r x else l x)

theorem stillFair {A : Type*} [Fintype A] [DecidableEq A]
    {d : Nat} {f : (A → Bool) → ℚ} (read : Reader d f)
    (active : Finset A) (more : d < active.card) (g : (A → Bool) → ℚ)
    (flips : ∀ i ∈ active, ∀ x,
      g (Function.update x i (!x i)) = -g x) :
    (∑ x, f x * g x) = 0 := by
  induction read generalizing active g with
  | answer d c =>
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
    let e : (A → Bool) ≃ (A → Bool) :=
      Function.Involutive.toPerm _
        (show Function.Involutive (fun x : A → Bool => Function.update x i (!x i)) by
          intro x
          simp)
    have h := Equiv.sum_comp e (fun x => c * g x)
    change (∑ x, c * g (Function.update x i (!x i))) = ∑ x, c * g x at h
    simp_rw [flips i hi, mul_neg, sum_neg_distrib] at h
    linarith only [h]
  | query d i hl hr il ir =>
    have small : d < (active.erase i).card := by
      by_cases hi : i ∈ active
      · rw [card_erase_of_mem hi]
        omega
      · rw [erase_eq_of_not_mem hi]
        omega
    have keep (b : Bool) (j : A) (hj : j ∈ active.erase i) (x : A → Bool) :
        (if (Function.update x j (!x j)) i = b then g (Function.update x j (!x j)) else 0) =
          -(if x i = b then g x else 0) := by
      obtain ⟨hne, ha⟩ := mem_erase.mp hj
      by_cases hb : x i = b <;> simp [Function.update_of_ne (Ne.symm hne), flips j ha, hb]
    have h := congrArg₂ (HAdd.hAdd (α := ℚ) (β := ℚ))
      (il _ small (fun x => if x i = false then g x else 0) (keep false))
      (ir _ small (fun x => if x i = true then g x else 0) (keep true))
    rw [← sum_add_distrib, add_zero] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro x _
    cases he : x i <;> simp [he]

#print axioms invariantScore
#print axioms projectedMass
#print axioms stillFair
end UnlabelledMaskAgreement
