import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi

/- Recover the formal trit from a plane of signed ternary sums. -/
namespace TernaryShiftRecovery

variable {G : Type} [AddCommGroup G]
abbrev F := ZMod 3
abbrev E (G : Type) := Module.End F (G → F)

def shift (u : G) : E G where
  toFun f x := f (x + u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem commuting (u v : G) : Commute (shift u) (shift v) := by
  change shift u * shift v = shift v * shift u
  apply LinearMap.ext
  intro f
  funext x
  change f (x + u + v) = f (x + v + u)
  rw [add_right_comm]

theorem shiftPowers (u : G) (n : ℕ) (f : G → F) (i : G) :
    ((shift u)^n) f i = f (i + n • u) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shift u)^n) f (i + u) = _
    rw [ih, add_assoc, add_comm u, succ_nsmul]

theorem endChar : CharP (E G) 3 := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff F 3 n]
  constructor
  · intro h
    have s := congrArg (fun a : E G => a (fun _ => 1) 0) h
    simpa only [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul,
      mul_one, LinearMap.zero_apply, Pi.zero_apply] using s
  · intro h
    apply LinearMap.ext
    intro f
    funext i
    rw [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul, h, zero_mul]
    rfl

def stencil (u v : G) : E G := 1 + shift u - shift v

theorem power (u v : G) (s : ℕ) (cycles : ∀ x : G, (3^s : ℕ) • x = 0) :
    (stencil u v)^(3^s : ℕ) = 1 := by
  letI : CharP (E G) 3 := endChar
  have h (x : G) : shift x ^ (3^s : ℕ) = 1 := by
    apply LinearMap.ext
    intro f
    funext i
    rw [shiftPowers, cycles, add_zero]
    rfl
  unfold stencil
  rw [sub_pow_char_pow_of_commute 3 s
        ((Commute.one_left _).add_left (commuting u v)),
      add_pow_char_pow_of_commute 3 s (Commute.one_left (shift u)),
      one_pow, h, h, add_sub_cancel_right]

abbrev Torus (s : ℕ) := ZMod (3^s) × ZMod (3^s)

theorem recover {s : ℕ} (u v : Torus s) (f : Torus s → F) :
    ((stencil u v) ^ (3^s - 1 : ℕ)) (stencil u v f) = f := by
  have cycles : ∀ x : Torus s, (3^s : ℕ) • x = 0 := by
    intro x
    apply Prod.ext <;> simp [nsmul_eq_mul]
  have gap : (3^s - 1 : ℕ) + 1 = 3^s := Nat.sub_add_cancel (Nat.one_le_pow s 3 (by decide))
  rw [← Module.End.mul_apply, ← pow_succ, gap, power u v s cycles]
  rfl

#print axioms TernaryShiftRecovery.recover
end TernaryShiftRecovery
