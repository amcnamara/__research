import PhysicalPnp.FixedProgramImage

/-! Place the program and its data on the two physical tapes. The
address interval, instruction image length and ticks are bounded directly
from the number of logical states, sites and rounds. -/
namespace PhysicalPnp.FixedProgram.Table

open PhysicalPnp.FixedProgram

def dataTape (v : Name k n→Bool) (i : ℤ) : Bool :=
  if i<0 then false else if h : i.toNat<size k n then
    v ((index k n).symm ⟨i.toNat,h⟩) else false

theorem data_at (v : Name k n→Bool) (p : Name k n) :
    dataTape v (address k n p)=v p := by
  change dataTape v ((index k n p).val : ℤ)=v p
  simp [dataTape,(index k n p).isLt]

theorem data_outside (v : Name k n→Bool) (i : ℤ) (outside : i<0 ∨ size k n≤i) :
    dataTape v i=false := by
  by_cases neg : i<0
  · simp [dataTape,neg]
  · have hi : ¬i.toNat<size k n := by omega
    simp [dataTape,neg,hi]

def config (v : Name k n→Bool) : Config := ⟨0,false,dataTape v⟩

theorem config_matches (v : Name k n→Bool) : Matches (address k n) (config v) ⟨false,v⟩ :=
  ⟨rfl,rfl,data_at v⟩

/-- A schedule determined by dimensions, wiring, origin and deadline.
The entries in the loader, decision and transition tables occur on the data tape. -/
def commands (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :=
  compile (address k n) (instructions k origin left right t j)

def rail (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :=
  program (commands k origin left right t j)

def clock (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :=
  2*(commands k origin left right t j).length

def prepared (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (source : Fin n→Fin 4) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :=
  line true (tapeImage (rail k origin left right t j) 0) (config (image R load read source))

theorem fixed_output (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (source : Fin n→Fin 4) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :
    hardware.read (evolve hardware.tick (prepared R load read source origin left right t j)
        (clock k origin left right t j) 0) =
      read (graphRun R left right (fun i=>load (origin i) (source i)) t j) :=
  (physical (address k n) (instructions k origin left right t j) _ _
    (config_matches (image R load read source)) output).trans (logical R load read source origin left right t j)

def commandBudget (k n t : ℕ) := (2*size k n+1)*accessBudget k n t

theorem resources (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :
    (rail k origin left right t j).length≤3*commandBudget k n t ∧
    clock k origin left right t j≤2*commandBudget k n t := by
  have bound := FixedProgram.resources (address k n) (instructions k origin left right t j)
    (size k n) (fun a _=>address_bound a.site)
  have accesses := Nat.mul_le_mul_left (2*size k n+1) (instruction_bound k origin left right t j)
  exact ⟨bound.1.trans (Nat.mul_le_mul_left _ accesses),bound.2.trans (Nat.mul_le_mul_left _ accesses)⟩

theorem rail_outside (data_ : List Cmd) (i : ℤ) (outside : i<0 ∨ data_.length≤i) :
    tapeImage data_ 0 i=idle := by
  by_cases neg : i<0
  · simp [tapeImage,neg]
  · have hi : data_.length≤i.toNat := by omega
    simp [tapeImage,neg,List.getElem?_eq_none hi]

end PhysicalPnp.FixedProgram.Table
