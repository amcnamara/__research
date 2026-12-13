import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace SerialPrismBranch

/-- Both copies of the site in the ordered inactive target list have
rail heads. A switch there cannot occupy either end of a live chord. -/
theorem blocked {k m b f i : ℕ} (size : 4*m ≤ k)
    (forks : f = 4*m ∨ f = b) (j : i < 2*k) :
    let x := k+f+2+i
    let rail := 10*k+6*m+8*b+3
    let pool := 14*k+6*m+12*b+2
    2 ≤ x ∧ x+1 < pool ∧ 2*x+3 < rail := by
  dsimp
  omega

/-- At most two code bits per cell on the easy side. On the hard side
the first switch is free, and the second can be on only at a zero
occurrence. The bit pair after the first switch has three choices. -/
def localOptions := Bool × {w : Bool × Bool // w.1 = false ∨ w.2 = false}

instance : Fintype localOptions := by unfold localOptions; infer_instance

theorem localCount : Fintype.card localOptions = 6 := by decide

theorem gain {k r : ℕ} (budget : 2*r ≤ k) : 2^r * 4^k ≤ 6^k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le budget
  rw [hd, pow_add, pow_add, ← mul_assoc, pow_mul, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

/-- Count the actual words using a common projection, with an arbitrary
binary description of B additional boundary and route values on the
easy side. E contains a nonconstant easy word. Add one for constant one. -/
theorem separation {E H C : Type*} [Fintype E] [Fintype H] [Fintype C]
    [Nonempty E] {B k p : ℕ} (size : 2*(B+p+1) ≤ k)
    (encode : E → C × (Fin B → Bool) × (Fin k → Fin 4))
    (restore : (C × (Fin k → localOptions)) → H)
    (separate : Function.Injective encode)
    (faithful : Function.Injective restore) :
    2^p * (Fintype.card E + 1) ≤ Fintype.card H := by
  have upper : Fintype.card E ≤ Fintype.card C * (2^B * 4^k) := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      using Fintype.card_le_of_injective encode separate
  have lower : Fintype.card C * 6^k ≤ Fintype.card H := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, localCount]
      using Fintype.card_le_of_injective restore faithful
  have pos : 0 < Fintype.card E := Fintype.card_pos
  calc
    _ ≤ 2^p * (2 * (Fintype.card C * (2^B * 4^k))) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = Fintype.card C * (2^(B+p+1) * 4^k) := by rw [pow_succ, pow_add]; ring
    _ ≤ Fintype.card C * 6^k := Nat.mul_le_mul_left _ (gain size)
    _ ≤ _ := lower

#print axioms blocked
#print axioms localCount
#print axioms separation

end SerialPrismBranch
