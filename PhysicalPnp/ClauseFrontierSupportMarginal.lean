import PhysicalPnp.ClauseFrontierSupportOccupancy

/-! The uniform diagonal density operator on legal pairs has a normalized
partial trace. Its population is exactly the fraction obtained by counting
the hidden completions of each visible guard value. -/
namespace PhysicalPnp.ClauseFrontierSupportReadout.Occupancy

open Std.Sat
open scoped BigOperators

abbrev Basis (n : ℕ) := Bool × (Fin n → Bool)

def population (F : CNF (Fin n)) : ℕ := (fiber F true).card+(fiber F false).card

theorem population_pos (F : CNF (Fin n)) : 0 < population F := by
  rw [population,fiber_on]
  positivity

noncomputable def joint (F : CNF (Fin n)) : Matrix (Basis n) (Basis n) ℝ :=
  Matrix.diagonal fun s => if live F s.1 s.2 then 1/(population F : ℝ) else 0

noncomputable def marginal (F : CNF (Fin n)) : Matrix Bool Bool ℝ :=
  fun b c => ∑ x : Fin n → Bool, joint F (b,x) (c,x)

theorem marginal_diag (F : CNF (Fin n)) :
    marginal F = Matrix.diagonal (fun b => (fiber F b).card/(population F : ℝ)) := by
  classical
  ext b c
  by_cases eq : b=c
  · subst c
    simp only [marginal,joint,Matrix.diagonal_apply_eq]
    rw [←Finset.sum_filter]
    simp [fiber,div_eq_mul_inv]
  · have ne (x : Fin n → Bool) : (b,x) ≠ (c,x) := fun h => eq (congrArg Prod.fst h)
    simp [marginal,joint,Matrix.diagonal_apply_ne _ eq,ne]

theorem marginal_trace (F : CNF (Fin n)) : (marginal F).trace = 1 := by
  rw [marginal_diag,Matrix.trace_diagonal,Fintype.sum_bool,←add_div]
  have nonzero : (population F : ℝ) ≠ 0 := by exact_mod_cast (population_pos F).ne'
  rw [←Nat.cast_add]
  exact div_self nonzero

theorem marginal_false (F : CNF (Fin n)) : marginal F false false = falseMass F := by
  simp [marginal_diag,falseMass,population]

theorem marginal_true (F : CNF (Fin n)) : marginal F true true = 1-falseMass F := by
  have norm := marginal_trace F
  rw [Matrix.trace,Fintype.sum_bool] at norm
  change marginal F true true + marginal F false false = 1 at norm
  rw [marginal_false] at norm
  linarith

end PhysicalPnp.ClauseFrontierSupportReadout.Occupancy
