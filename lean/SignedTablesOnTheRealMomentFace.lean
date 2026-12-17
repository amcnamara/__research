import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix Polynomial

/-!
A signed table can be moved by a multiple of any prescribed nonzero
integer along the line through a rational positive table. Preserve a
chosen nonzero minor, with simultaneous nonzero entries included as
additional diagonal blocks. Two such multiples suffice even when a
specific exact expectation must remain nonzero.
-/

namespace SignedTablesOnTheRealMomentFace

variable {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

def pencil (P Z : Matrix I I K) (a : K) : Matrix I I K :=
  Matrix.of fun i j => Z i j + a * (P i j - Z i j)

noncomputable def traceDet (P Z : Matrix I I K) : K[X] :=
  (Matrix.of fun i j => C (Z i j) + X * C (P i j - Z i j)).det

omit [CharZero K] in
theorem evaluated (P Z : Matrix I I K) (a : K) :
    eval a (traceDet P Z) = (pencil P Z a).det := by
  unfold traceDet
  change (evalRingHom a) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval a (C (Z i j) + X * C (P i j - Z i j)) = _
  simp [pencil]

theorem arbitrarilyLarge (p : K[X]) (hp : eval 1 p ≠ 0)
    (d : ℕ) (hd : d ≠ 0) (b : ℕ) :
    ∃ n : ℕ, b < n ∧ eval (((d : K) * n)) p ≠ 0 := by
  by_contra! h
  let f : ℕ → K := fun m => (d : K) * ↑(b + 1 + m)
  have inj : Function.Injective f := by
    intro m n he
    have pos : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hh := mul_left_cancel₀ pos he
    exact Nat.add_left_cancel (Nat.cast_injective hh)
  have zero := eq_zero_of_infinite_isRoot p
    (Set.infinite_of_injective_forall_mem inj fun m => h _ (by omega : b < b+1+m))
  exact hp (by simp [zero])

theorem extend (P Z : Matrix I I K) (hP : P.det ≠ 0)
    (d : ℕ) (hd : d ≠ 0) (b : ℕ) :
    ∃ n : ℕ, b < n ∧ (pencil P Z ((d : K)*n)).det ≠ 0 := by
  have one : pencil P Z 1 = P := by ext; simp [pencil]
  have h : eval 1 (traceDet P Z) ≠ 0 := by rw [evaluated, one]; exact hP
  obtain ⟨n, hn, good⟩ := arbitrarilyLarge _ h d hd b
  exact ⟨n,hn,by rwa [evaluated] at good⟩

omit [CharZero K] in
theorem detect (x y a b : K) (ne : a ≠ b)
    (ha : y + a * (x-y) = 0) (hb : y + b * (x-y) = 0) : y = 0 := by
  have h : (a-b) * (x-y) = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr (add_left_cancel (ha.trans hb.symm))
  have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  simpa [hz] using ha

#print axioms evaluated
#print axioms arbitrarilyLarge
#print axioms extend
#print axioms detect
end SignedTablesOnTheRealMomentFace
