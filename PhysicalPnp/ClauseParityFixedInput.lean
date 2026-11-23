import PhysicalPnp.ClauseParityPadding
import PhysicalPnp.SpectralRawFormula

/-! One variable count and one width-three clause count for all raw SAT
words of a given bit length, including malformed words and sparse names. -/

namespace PhysicalPnp.ClauseParityFixedInput

open LocalReferenceSpin (Formula Spin cap)
open SpectralRawFormula (Packed parse)
open ClauseParityPadding (fit)

def spinCount (size : ℕ) := 2*(size+1)
def clauses (size : ℕ) := 18*(size+1)

private def first (size : ℕ) : Fin (spinCount size) := ⟨0,by unfold spinCount; omega⟩

theorem room (x : Word) (p : Packed) (h : parse x=some p) :
    Fintype.card (Spin p.formula)≤spinCount x.length ∧
    (ClauseParityTernary.compile p.formula).length+spinCount x.length≤clauses x.length := by
  obtain ⟨names,bits⟩ := SpectralRawFormula.parse_budget x p h
  have count := ClauseParityTernary.clause_count p.formula
  rw [LocalReferenceSpin.factor_count] at count
  have size := LocalReferenceSpin.spin_count p.formula
  simp only [spinCount,clauses,LocalReferenceSpin.literalCount] at *
  omega

def board (x : Word) : Formula (spinCount x.length) :=
  match h : parse x with
  | some p => fit (room x p h).1 (first x.length) (clauses x.length) (ClauseParityTernary.compile p.formula)
  | none => fit (Nat.zero_le _) (first x.length) (clauses x.length) ([[]] : Formula 0)

private theorem board_some (x : Word) (p : Packed) (h : parse x=some p) :
    board x=fit (room x p h).1 (first _) (clauses x.length) (ClauseParityTernary.compile p.formula) := by
  unfold board
  split
  · rename_i p' found
    obtain rfl := Option.some.inj (found.symm.trans h)
    rfl
  · simp_all

private theorem board_none (x : Word) (h : parse x=none) :
    board x=fit (Nat.zero_le _) (first _) (clauses x.length) ([[]] : Formula 0) := by
  unfold board
  split <;> simp_all

theorem board_length (x : Word) : (board x).length=clauses x.length := by
  unfold board
  split
  · rename_i p h
    exact ClauseParityPadding.fit_length _ _ _ (room x p h).2
  · apply ClauseParityPadding.fit_length
    simp [spinCount,clauses]
    omega

theorem board_width (x : Word) : ∀ c∈board x,c.length≤3 := by
  unfold board
  split
  · exact ClauseParityPadding.fit_width _ _ _ _ (ClauseParityTernary.width_three _)
  · apply ClauseParityPadding.fit_width
    simp

/-- Only the variables appearing on the raw input have initially been named.
All further compilation and padding has exactly one extension per witness. -/
def models (x : Word) (p : Packed) (h : parse x=some p) :
    ParsimoniousCNF.Models (board x) ≃ ParsimoniousCNF.Models p.formula := by
  rw [board_some x p h]
  exact (ClauseParityPadding.models ..).trans (ClauseParityTernary.models p.formula)

theorem sat_iff (x : Word) : HistoryCNF.BinarySAT x ↔ ∃ z,(board x).eval z=true := by
  rw [SpectralRawFormula.parse_sat]
  cases h : parse x with
  | some p =>
    simp only [Option.some.injEq,exists_eq_left']
    exact nonempty_subtype.symm.trans ((models x p h).symm.nonempty_congr.trans nonempty_subtype)
  | none =>
    simp only [reduceCtorEq,false_and,exists_false, false_iff]
    rintro ⟨z,hz⟩
    rw [board_none x h] at hz
    exact Bool.noConfusion ((ClauseParityPadding.fit_eval ..).mp hz).1

end PhysicalPnp.ClauseParityFixedInput
