import PhysicalPnp.ClauseParityFixedInput
import Mathlib.Logic.Equiv.Fin.Basic

/-! Place a raw SAT program in blocks of five physical sites. At most four
unused positions remain. They carry no clauses and may take either value. -/

namespace PhysicalPnp.PairQuantumRawLayout

open Std.Sat (CNF)
open ClauseParityFixedInput (spinCount board)

abbrev Site (b : ℕ) := Fin b × Fin 5
def blocks (d : ℕ) := (d+4)/5

theorem room (d : ℕ) : d≤blocks d*5 ∧ blocks d*5≤d+4 := by unfold blocks; omega

def place (d : ℕ) : Fin d ↪ Site (blocks d) :=
  (Fin.castLEEmb (room d).1).trans finProdFinEquiv.symm.toEmbedding

def extend (z : Fin d→Bool) (p : Site (blocks d)) := if h : (finProdFinEquiv p).val<d then z ⟨_,h⟩ else false

theorem extend_site (z : Fin d→Bool) : extend z∘place d=z := by
  funext i
  simp [extend,place,Nat.mod_add_div]

def formula (w : Word) : CNF (Site (blocks (spinCount w.length))) :=
  (board w).relabel (place _)

theorem sat (w : Word) : HistoryCNF.BinarySAT w ↔ ∃x,(formula w).eval x=true := by
  rw [ClauseParityFixedInput.sat_iff]
  exact ⟨fun ⟨z,h⟩=>⟨extend z,by simp only [formula,CNF.eval_relabel,extend_site,h]⟩,
    fun ⟨x,h⟩=>⟨x∘place _,by simpa only [formula,CNF.eval_relabel] using h⟩⟩

theorem width_three (w : Word) : ∀c∈formula w,c.length≤3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa only [CNF.Clause.relabel,List.length_map] using ClauseParityFixedInput.board_width w d hd

theorem resources (w : Word) :
    (formula w).length=18*(w.length+1) ∧
    Fintype.card (Site (blocks (spinCount w.length)))≤2*(w.length+1)+4 := by
  refine ⟨?_,?_⟩
  · simpa only [formula,CNF.relabel,List.length_map] using ClauseParityFixedInput.board_length w
  · simpa only [Site,Fintype.card_prod,Fintype.card_fin] using (room (spinCount w.length)).2

end PhysicalPnp.PairQuantumRawLayout
