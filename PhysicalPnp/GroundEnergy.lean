import PhysicalPnp.Verification
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Minimize the verifier history energy over the bounded witness and the entire
finite record. This ideal minimum differs from the energy of a prepared sample. -/

namespace PhysicalPnp.Verification

def witnessEnergies (V : Machine) (x w : Word) (t : ℕ) : Set ℕ :=
  {e | ∃ h : History V.Site t,
    energy V.signalRule (initialWindow (loadPair V.device x w) 0 t) V.device.read true h = e}

def feasibleEnergies (V : Machine) (x : Word) (limit t : ℕ) : Set ℕ :=
  {e | ∃ w : Word, w.length ≤ limit ∧ e ∈ witnessEnergies V x w t}

/-- An honest computation pays at most one unit, the output pin, for any requested answer. -/
theorem honest_energy_le_one {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (row : Window S t) (read : S → Bool) (b : Bool) :
    energy rule row read b (build rule row) ≤ 1 := by
  have valid := (check_iff_build rule row (build rule row)).mpr rfl
  have zero := (defects_zero_iff rule row _).mpr valid
  unfold energy
  rw [zero, zero_add]
  split <;> decide

private theorem witness_small (V : Machine) (x w : Word) (t : ℕ) :
    ∃ e ∈ witnessEnergies V x w t, e ≤ 1 := by
  let row := initialWindow (loadPair V.device x w) 0 t
  exact ⟨_, ⟨build V.signalRule row, rfl⟩,
    honest_energy_le_one V.signalRule row V.device.read true⟩

private theorem least_penalty (energies : Set ℕ) (b : Bool) (zero : 0 ∈ energies ↔ b = true)
    (small : ∃ e ∈ energies, e ≤ 1) : IsLeast energies (if b then 0 else 1) := by
  cases hx : b with
  | true => exact ⟨zero.mpr hx, fun _ _ => Nat.zero_le _⟩
  | false =>
    have absent : 0 ∉ energies := fun hz => Bool.noConfusion (hx.symm.trans (zero.mp hz))
    obtain ⟨e, he, small⟩ := small
    have positive {a : ℕ} (ha : a ∈ energies) : 0 < a :=
      Nat.pos_of_ne_zero (fun h => absent (h ▸ ha))
    have one : e = 1 := Nat.le_antisymm small (positive he)
    exact ⟨one ▸ he, fun _ ha => positive ha⟩

/-- Optimizing the history with the witness pinned gives the same energy, one,
for every rejected witness, independent of how many input bits it gets wrong. -/
theorem pinned_minimum_energy (V : Machine) (x w : Word) (t : ℕ) (b : Bool)
    (result : (V.run (V.initial x w) t).control = .halt b) :
    IsLeast (witnessEnergies V x w (t + t + 1)) (if b then 0 else 1) := by
  apply least_penalty _ _ _ (witness_small ..)
  simpa only [witnessEnergies, Set.mem_setOf_eq, energy_zero_iff, Observed] using
    observed_halt_iff V x w t b true result

/-- For the same verifier and polynomial budgets at all lengths, the minimum is
exactly zero on yes inputs and exactly one on no inputs. -/
theorem np_minimum_energy {L : Language} (mem : InNP L) :
    ∃ (V : Machine) (s clock : Polynomial ℕ), ∀ x : Word,
      IsLeast (feasibleEnergies V x (s.eval x.length) (clock.eval x.length))
        (if L x then 0 else 1) := by
  obtain ⟨V, s, clock, spec⟩ := np_zero_energy mem
  refine ⟨V, s, clock, fun x => least_penalty _ _ (spec x).symm ?_⟩
  obtain ⟨e, he, small⟩ := witness_small V x [] (clock.eval x.length)
  exact ⟨e, ⟨[], Nat.zero_le _, he⟩, small⟩

/-- One additional output constraint beyond the input pins and transitions. -/
def terms (t : ℕ) : ℕ := (t + 1) ^ 2 + 1

theorem polynomial_term_count (clock : Polynomial ℕ) (n : ℕ) :
    terms (clock.eval n) = ((clock + 1) ^ 2 + 1).eval n := by
  simp [terms, Polynomial.eval_pow]

/-- A read of the minimum violations per term with error strictly below half
the normalized gap recovers the answer. Preparing or locating the minimum is a premise. -/
theorem read_minimum {energies : Set ℕ} {e : ℕ} (b : Bool)
    (he : IsLeast energies e) (spec : IsLeast energies (if b then 0 else 1))
    (t : ℕ) (y : ℝ) (accuracy : |y - e / (terms t : ℝ)| < (1 / (terms t : ℝ)) / 2) :
    y < (1 / (terms t : ℝ)) / 2 ↔ b = true := by
  have value := he.unique spec
  have gap : 0 < (1 : ℝ) / (terms t : ℝ) := by unfold terms; positivity
  rw [abs_lt] at accuracy
  cases b <;> simp_all
  linarith

end PhysicalPnp.Verification
