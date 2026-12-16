import KeepingASecondNonzeroEvaluation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace SeveralZeroSums

open SecondEvaluation

/-- The zero-sum hypothesis uses indexed terms, so repeated contributions are allowed. -/
def bound (G : Type*) [AddCommGroup G] (D : ℕ) : Prop :=
  ∀ a : Fin D → G, ∃ s : Fin D → Bool, (∃ j, s j = true) ∧
    (∑ j, if s j then a j else 0) = 0

def bit : (n : ℕ) → Cube n → Fin n → Bool
  | 0,_,i => Fin.elim0 i
  | n+1,x,i => Fin.cases x.1 (bit n x.2) i

theorem zero (n : ℕ) : ∀ i, bit n (blank n) i = false := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [bit,blank] using ih j

theorem turnsOn (n : ℕ) (x : Cube n) (ne : x ≠ blank n) :
    ∃ i, bit n x i = true := by
  induction n with
  | zero => exact False.elim (ne (by cases x; rfl))
  | succ n ih =>
    obtain ⟨b,y⟩ : Bool × Cube n := x
    cases b
    · obtain ⟨i,hi⟩ := ih y (fun eq => ne (congrArg (Prod.mk false) eq))
      exact ⟨i.succ,by simpa [bit] using hi⟩
    · exact ⟨0,rfl⟩

variable {n d D : ℕ}

abbrev Mask (n D : ℕ) := Fin n → Fin D → Bool

def enable (s : Mask n D) (w : Cube n) : Mask n D :=
  fun i j => bit n w i && s i j

/-- A block changes every affected permission at once. The certificate
only needs to have low degree on the disjoint switches, and need only be
sound when the aggregate condition is preserved. Its codomain does not
need to agree with the finite group of the aggregate test. -/
theorem second {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    (hD : bound G D) (a : Fin (d+1) → Fin D → G)
    (H : Mask (d+1) D → Prop) (p : Mask (d+1) D → K)
    (nz : p (fun _ _ => false) ≠ 0)
    (cert : ∀ x, (∑ i, ∑ j, if x i j = true then a i j else 0) = 0 → p x ≠ 0 → H x)
    (deg : ∀ s : Mask (d+1) D, low (d+1) (fun w => p (enable s w)) d) :
    ∃ x : Mask (d+1) D, (∃ i j, x i j = true) ∧
      (∑ i, ∑ j, if x i j then a i j else 0) = 0 ∧ H x := by
  have hb := fun i => hD (a i)
  let s := fun i => Classical.choose (hb i)
  have spec := fun i => Classical.choose_spec (hb i)
  have he : enable s (blank (d+1)) = fun _ _ => false := by
    funext i j
    simp [enable, zero]
  obtain ⟨w,ne,hp⟩ := insert_some d (fun w => p (enable s w)) (deg s) (by simpa only [he] using nz)
  have good : (∑ i, ∑ j, if enable s w i j then a i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    cases hi : bit (d+1) w i with
    | false => simp [enable,hi]
    | true => simpa [enable,hi,s] using (spec i).2
  obtain ⟨i,hi⟩ := turnsOn _ _ ne
  obtain ⟨j,hj⟩ := (spec i).1
  refine ⟨enable s w,⟨i,j,?_⟩,good,cert _ good hp⟩
  simp [enable,hi,s,hj]

#print axioms second

end SeveralZeroSums
