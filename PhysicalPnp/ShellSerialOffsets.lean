import PhysicalPnp.ShellSerialGeometry
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Polynomial head positions for every shell port, measured from an offset
equal to the volume of the box. Negative steps from that offset have uniform
nonnegative-coefficient polynomials even when the side has a constant term. -/

namespace PhysicalPnp.ShellSerial

noncomputable def powerPred (size : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => 0
  | k+1 => powerPred size k * (size+2) + (size+1)

theorem powerPred_eval (size : Polynomial ℕ) (k n : ℕ) :
    (powerPred size k).eval n + 1 = (size.eval n + 2)^k := by
  induction k with
  | zero => simp [powerPred]
  | succ k ih =>
    simp only [powerPred, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat, pow_succ]
    rw [← ih]
    ring

noncomputable def portPosition (d : ℕ) (size : Polynomial ℕ) (z : Port d) : Polynomial ℕ :=
  if z.2 then (size+2)^d + (size+2)^z.1.val
  else (size+2)^z.1.val * powerPred size (d-z.1.val)

theorem portPosition_eval (d : ℕ) (size : Polynomial ℕ) (z : Port d) (n : ℕ) :
    (portPosition d size z).eval n =
      if z.2 then volume d (size.eval n) + (size.eval n+2)^z.1.val
      else volume d (size.eval n) - (size.eval n+2)^z.1.val := by
  obtain ⟨i,s⟩ := z
  cases s with
  | true => simp [portPosition, volume]
  | false =>
    simp only [portPosition, Bool.false_eq_true, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_ofNat, volume]
    have sum : i.val + (d-i.val) = d := Nat.add_sub_of_le (Nat.le_of_lt i.isLt)
    have val := congrArg (fun v => (size.eval n+2)^i.val * v) (powerPred_eval size (d-i.val) n)
    simp only [Nat.mul_add, Nat.mul_one, ← pow_add, sum] at val
    omega

end PhysicalPnp.ShellSerial
