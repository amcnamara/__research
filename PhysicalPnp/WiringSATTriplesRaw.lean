import PhysicalPnp.WiringSATTriplesLayout
import PhysicalPnp.SpectralRawFormula

/-! Executable raw binary SAT front end for the positive exact-one board.
Malformed inputs and a parsed empty clause are replaced by two opposing
nonempty units. The empty formula keeps its satisfying empty assignment.
Numerical labels are contiguous, including on files using redundant digits. -/

namespace PhysicalPnp.WiringSATTriples

open Std.Sat (CNF)
open SharingCircle (Triple)
open LocalReferenceSpin (Formula literalCount)
open WiringResidue (Wiring)
open SpectralRawFormula (Packed)

def contradiction : Packed := ⟨[0],[[((0 : Fin 1),true)],[((0 : Fin 1),false)]]⟩

theorem contradiction_no (x : Fin contradiction.names.length → Bool) :
    contradiction.formula.eval x=false := by
  revert x; decide

def clean (p : Packed) := if []∈p.formula then contradiction else p

def source (w : Word) : Packed := ((SpectralRawFormula.parse w).map clean).getD contradiction

theorem nonempty_rows (w : Word) : []∉(source w).formula := by
  unfold source
  cases h : SpectralRawFormula.parse w with
  | none => decide
  | some p =>
    change []∉(clean p).formula
    by_cases bad : []∈p.formula
    · rw [clean,if_pos bad]; decide
    · rw [clean,if_neg bad]; exact bad

private theorem clean_sat (p : Packed) : (∃x,(clean p).formula.eval x=true) ↔ ∃x,p.formula.eval x=true := by
  by_cases bad : []∈p.formula
  · rw [clean,if_pos bad]
    constructor
    · rintro ⟨x,h⟩; rw [contradiction_no] at h; contradiction
    · rintro ⟨x,h⟩
      have wrong := List.all_eq_true.mp (show p.formula.all (CNF.Clause.eval x)=true from h) [] bad
      contradiction
  · rw [clean,if_neg bad]

theorem source_iff (w : Word) : (∃x,(source w).formula.eval x=true) ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat,source]
  cases h : SpectralRawFormula.parse w with
  | none => simp [contradiction_no]
  | some p => simp [clean_sat]

def board (w : Word) : Wiring ℕ := dense (compile (source w).formula)
def ports (w : Word) : ℕ := (directory (compile (source w).formula)).length

theorem board_iff (w : Word) : (∃ a : ℕ→Bool, ∀t∈board w,t.Holds a) ↔ HistoryCNF.BinarySAT w :=
  (dense_feasible _).trans (source_iff w)

theorem board_proper (w : Word) : ∀t∈board w,t.sites.Nodup := dense_proper _

theorem board_support (w : Word) (i : ℕ) : (∃t∈board w,i∈t.sites) ↔ i<ports w :=
  dense_used _ _

theorem board_length (w : Word) : (board w).length=3+(source w).names.length+
    3*(source w).formula.length+4*literalCount (source w).formula := by
  simp only [board,dense,List.length_map,rows_count]

theorem ports_exact (w : Word) : ports w=4+2*(source w).names.length+
    2*(source w).formula.length+5*literalCount (source w).formula := directory_length _

theorem source_cases (w : Word) : source w=contradiction ∨
    SpectralRawFormula.parse w=some (source w) := by
  unfold source
  cases h : SpectralRawFormula.parse w with
  | none => exact Or.inl rfl
  | some p => by_cases bad : []∈p.formula <;> simp [clean,bad]

theorem raw_sizes (w : Word) : (board w).length≤18+2*w.length ∧ ports w≤20+3*w.length := by
  rw [board_length,ports_exact]
  obtain h|h := source_cases w
  · rw [h]
    change 3+1+3*2+4*2≤_ ∧ 4+2*1+2*2+5*2≤_
    omega
  · obtain ⟨k,len⟩ := SpectralRawFormula.parse_budget w (source w) h
    unfold literalCount; omega

/-- Each junction spells its positive row followed by its three binary
exclusions. The resulting file uses the ordinary original SAT grammar. -/
def file (w : Word) := HistoryCNF.serialize (WiringResidue.formula (numbered (source w).formula))

theorem file_iff (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff]
  simp only [WiringResidue.checks]
  exact (numbered_feasible _).trans (source_iff w)

theorem printed_records (ts : Wiring α) : LocalCNF.records (WiringResidue.formula ts)=13*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change LocalCNF.records (t.rows++WiringResidue.formula ts)=_
    rw [LocalCNF.records_append,ih,show LocalCNF.records t.rows=13 from rfl,List.length_cons]
    omega

theorem file_length (w : Word) :
    (file w).length≤1+(2*(ports w).size+3)*(13*(board w).length) := by
  have h := HistoryCNF.serialize_length (WiringResidue.formula (numbered (source w).formula))
  rw [printed_records] at h
  have count_ : (numbered (source w).formula).length=(board w).length := by
    rw [board,dense_eq,List.length_map]
  exact h.trans_eq (by rw [count_]; rfl)

theorem file_polynomial (w : Word) : (file w).length≤1+(43+6*w.length)*(13*(18+2*w.length)) := by
  have sizes := raw_sizes w
  have small : (ports w).size≤ports w := Nat.size_le.mpr Nat.lt_two_pow_self
  apply (file_length w).trans
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 13 sizes.1)

end PhysicalPnp.WiringSATTriples
