import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
A sparse closure holds the inspected groups fixed. Each remaining boundary
pair can be contracted with opposite signs. A collection of letters depending
on one group can then realize any desired joint prefix increment.
-/

namespace MeasuringPlantedLettersAfterOldPins

open Finset

theorem held {a v t : ℕ} (bound : 4 * v ≤ 7 * t + 4 * a)
    (expansion : 0 < t → 9 * t < 5 * v) :
    t ≤ 20 * a ∧ v ≤ 36 * a := by omega

theorem disjointPairs {v : ℕ} (fresh : 7 * 2 < 4 * v) (upper : v ≤ 4) :
    v = 4 := by omega

/-- Add the r boundary edges whose two outer endpoints occur in
    the t selected outer triples before counting the quotient groups. -/
theorem contract {v u t r : ℕ} (fresh : 7 * (t+r) < 4 * v) (count : v = u+r)
    (oldPair : t = 2 → 5 ≤ v) (oldSingle : t = 1 → v = 3) :
    7 * t < 4 * u ∧ (t = 2 → 5 ≤ u) ∧ (t = 1 → u = 3) := by omega

abbrev Letter := ZMod 29

def allowed (d : ℕ) (x : Letter) : Prop := ∃ i : ℕ, i ≤ d ∧ (i : Letter) = x

def digit (b : Bool) : Letter := if b then 1 else 0

theorem narrow (x y z a : Letter) (u v w : Bool) (h : allowed 4 (x+y+z-a)) :
    allowed 7 ((x+digit u)+(y+digit v)+(z+digit w)-a) := by
  obtain ⟨i, hi, eq⟩ := h
  have d (b : Bool) : ∃ n : ℕ, n ≤ 1 ∧ (n : Letter) = digit b := by
    cases b
    · exact ⟨0, by decide, by simp [digit]⟩
    · exact ⟨1, by decide, by simp [digit]⟩
  obtain ⟨j,hj,ej⟩ := d u
  obtain ⟨k,hk,ek⟩ := d v
  obtain ⟨l,hl,el⟩ := d w
  refine ⟨i+j+k+l, by omega, ?_⟩
  simp only [Nat.cast_add,eq,ej,ek,el]
  abel

theorem boundary (x c a : Letter) (u v : Bool) :
    allowed 7 (c + (x+digit u) + ((a-c-x)+digit v) - a) := by
  have h : allowed 4 (c+x+(a-c-x)-a) := ⟨0, by decide, by push_cast; abel⟩
  simpa [digit] using narrow c x (a-c-x) a false u v h

variable {I V : Type} [Fintype I] [AddCommGroup V]

def delta (q : I → Letter → V) (x : Letter) (b : I → Bool) :=
  ∑ i, if b i then q i (x+1) - q i x else 0

theorem reset (q : I → Letter → V) (onto : ∀ x, Function.Surjective (delta q x))
    (enter leave : V) :
    ∃ b : Letter → I → Bool, ∀ x, enter + ∑ i, q i (x+digit (b x i)) = leave := by
  classical
  choose b h using fun x => onto x (leave - enter - ∑ i, q i x)
  refine ⟨b, ?_⟩
  intro x
  have s : ∑ i, q i (x+digit (b x i)) = (∑ i, q i x) + delta q x (b x) := by
    unfold delta
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases (b x i) <;> simp [digit]
  rw [s, h]
  abel

#print axioms held
#print axioms disjointPairs
#print axioms contract
#print axioms narrow
#print axioms boundary
#print axioms reset
end MeasuringPlantedLettersAfterOldPins
