import PhysicalPnp.ShellHardwareBudget
import Mathlib.Data.Nat.Log

/-! Even at increasing dimension, the full *input table* for a local update
has polynomially many rows in the number of occupied surface sites when
the per-cell alphabet size is fixed. Producing the entries uniformly is a
separate obligation. The count includes every combination of wall flags and
missing ports, including combinations the physical geometry never supplies. -/

namespace PhysicalPnp.ShellSerial

abbrev LocalObservation (d q : ℕ) := Fin q × Tags d × (Port d → Option (Fin q))

theorem table_rows (d q : ℕ) :
    Fintype.card (LocalObservation d q) = q * (2*(q+1))^(2*d) := by
  simp only [LocalObservation, Tags, Port, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
  rw [Nat.mul_comm d 2, mul_pow]

theorem corners_le_surface (d m : ℕ) : 2^(d+2) ≤ surfaceSites (d+2) m := by
  calc 2^(d+2) = 2*2^(d+1) := by rw [pow_succ 2 (d+1), Nat.mul_comm]
       _ ≤ 2*(m+2)^(d+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
       _ ≤ _ := two_faces d m

theorem table_bound (d m q : ℕ) :
    Fintype.card (LocalObservation (d+2) q) ≤
      q * (surfaceSites (d+2) m)^(2 * Nat.clog 2 (2*(q+1))) := by
  let h := Nat.clog 2 (2*(q+1))
  have alphabet : 2*(q+1) ≤ 2^h := Nat.le_pow_clog (by decide) _
  rw [table_rows]
  apply Nat.mul_le_mul_left
  calc (2*(q+1))^(2*(d+2)) ≤ (2^h)^(2*(d+2)) := Nat.pow_le_pow_left alphabet _
       _ = (2^(d+2))^(2*h) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
       _ ≤ _ := Nat.pow_le_pow_left (corners_le_surface d m) _

theorem binary_table (d m : ℕ) :
    Fintype.card (LocalObservation (d+2) 2) ≤ 2 * (surfaceSites (d+2) m)^6 := by
  have exponent : 2 * Nat.clog 2 (2*(2+1)) = 6 := by norm_num [Nat.clog]
  simpa only [exponent] using table_bound d m 2

end PhysicalPnp.ShellSerial
