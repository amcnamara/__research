import PhysicalPnp.ClauseFrontierSupportMarginal
import PhysicalPnp.ClauseFrontierSupportCopies

/-! Apply the collective measurement theorem to the calculated partial traces
of the actual guarded CNF family. A detector sees only these independent
visible systems; its matrix is shared across the two public signs. -/
namespace PhysicalPnp.ClauseFrontierSupportReadout.Occupancy

open Std.Sat
open ClauseFrontierSupportCopies
open VerifierMaskFlagMeasurement (qubit probability Transcript)
open FixedSearchFingerprint (Effect)

noncomputable def density (F : CNF (Fin n)) : Matrix Bool Bool ℂ :=
  (marginal F).map (fun a => (a : ℂ))

theorem density_eq (F : CNF (Fin n)) : density F = qubit (1-falseMass F) := by
  ext b c
  by_cases eq : b=c
  · subst c
    cases b <;> simp [density,qubit,marginal_true,marginal_false]
  · simp [density,qubit,marginal_diag,Matrix.diagonal_apply_ne _ eq,eq]

namespace Pair
open TourSwitchClauseRouter.RareSector (formula)

theorem density_no (n : ℕ) : density (formula n false) = qubit 1 := by
  rw [density_eq,mass]
  simp

theorem density_yes (n : ℕ) : density (formula n true) = qubit (1-rare (n+1)) := by
  rw [density_eq,mass]
  rfl

theorem copies (n : ℕ) (E : Effect (Transcript r))
    (no : probability E (density (formula n false)) ≤ 1/3)
    (yes : 2/3 ≤ probability E (density (formula n true))) : 2^(n+1)+1 ≤ 2*r := by
  rw [density_no] at no
  rw [density_yes] at yes
  exact quantum_budget _ E no yes

/-- Every polynomial in either original guarded word length eventually
underestimates the number of independent visible systems required. -/
theorem beyond_file_budget (C d : ℕ) : ∃ start, ∀ n ≥ start, ∀ r, ∀ E : Effect (Transcript r),
    probability E (density (formula n false)) ≤ 1/3 →
    2/3 ≤ probability E (density (formula n true)) →
    ∀ sign, C*((raw n sign).length+1)^d < r := by
  obtain ⟨N,big⟩ := scale C d
  refine ⟨N,?_⟩
  intro n hn r E no yes sign
  have need := copies n E no yes
  have expensive := big n hn sign
  rw [Nat.mul_assoc] at expensive
  omega

end Pair
end PhysicalPnp.ClauseFrontierSupportReadout.Occupancy
