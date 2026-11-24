import PhysicalPnp.ClauseTwoTerminalStages
import PhysicalPnp.ClauseTwoTerminalWitness

/-! An arbitrary finite CNF drives the two-terminal panel. There is one
extra variable stage so the empty file also has two distinct terminals. -/
namespace PhysicalPnp.ClauseTwoTerminal

open Std.Sat
open ClauseSyndrome (Signal Choice Cell reading outputs)
open LocalReferenceSpin (Formula Occ literal allOccurrences literalCount)
open ClauseMatchedPairs.Syndrome (labels)
open private formula_all occurrences_length from PhysicalPnp.LocalReferenceSpin

def address (F : Formula n) (k : Fin (allOccurrences F).length) : Occ F := (allOccurrences F).get k

def wiring (F : Formula n) : Wiring (n+1) F.length (allOccurrences F).length := fun k=>
  let o := address F k
  let l := literal F o
  ⟨l.1.succ,!l.2,o.1⟩

def order (F : Formula n) := List.finRange (allOccurrences F).length
def panel (F : Formula n) := cells (wiring F) (order F)
def demand (F : Formula n) : Signal (Size (n+1) F.length (allOccurrences F).length) :=
  code _ (Finset.univ : Signal (n+1+F.length))

def assignment (_F : Formula n) (ks : List Choice) (i : Fin n) :=
  polarity (choices (n+1) ks i.succ)

private theorem not_complement (x y : Bool) : x≠!y ↔ x=y := by cases x <;> cases y <;> decide

private theorem clause_bits (C : CNF.Clause (Fin n)) (x : Fin n→Bool) :
    C.eval x=true ↔ ∃k : Fin C.length,x (C.get k).1=(C.get k).2 := by
  simp only [CNF.Clause.eval,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨l,mem,ok⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨k,by simpa [eq_comm] using ok⟩
  · rintro ⟨k,ok⟩
    exact ⟨_,List.get_mem _ k,by simpa [eq_comm] using ok⟩

theorem served_formula (F : Formula n) (a : Fin (n+1)→Bool) :
    Served (wiring F) a ↔ F.eval (fun i=>a i.succ)=true := by
  rw [formula_all]
  constructor
  · intro yes j
    obtain ⟨k,member,ok⟩ := yes j
    let o := address F k
    change o.1=j at member
    change a (literal F o).1.succ≠!(literal F o).2 at ok
    have same := (not_complement ..).mp ok
    obtain ⟨c,l⟩ := o
    subst j
    exact (clause_bits ..).mpr ⟨l,same⟩
  · intro sat j
    obtain ⟨l,ok⟩ := (clause_bits ..).mp (sat j)
    obtain ⟨k,h⟩ := List.mem_iff_get.mp (ClauseMatchedPairs.mem_occurrence F ⟨j,l⟩)
    refine ⟨k,?_,?_⟩
    · change ((allOccurrences F).get k).1=_
      rw [h]
    · change a (literal F ((allOccurrences F).get k)).1.succ≠!(literal F ((allOccurrences F).get k)).2
      rw [h]
      exact (not_complement ..).mpr ok

theorem original_model (F : Formula n) (ks : List Choice) (hit : reading (panel F) ks=some (demand F)) :
    F.eval (assignment F ks)=true := by
  have t := recover_tally (wiring F) (order F) (List.nodup_finRange _) ks (demand F) hit
  obtain ⟨all,odd⟩ := (tally_iff _ _ (List.nodup_finRange _) _ _ Finset.univ).mp t
  exact (served_formula F _).mp (decode _ _ _ _ all odd)

theorem panel_iff (F : Formula n) : demand F∈outputs (panel F) ↔ ∃x,F.eval x=true := by
  constructor
  · intro yes
    obtain ⟨ks,hit⟩ := (ClauseSyndrome.reachable ..).mp yes
    exact ⟨_,original_model F ks hit⟩
  · rintro ⟨x,sat⟩
    let a : Fin (n+1)→Bool := Fin.cases false x
    have good : Served (wiring F) a := (served_formula F a).mpr (by simpa [a] using sat)
    let pick (j : Fin F.length) := Classical.choose (good j)
    have chosen (j : Fin F.length) := Classical.choose_spec (good j)
    apply (attainable (wiring F) (order F) (List.nodup_finRange _) Finset.univ).mpr
    exact ⟨side ∘ a,controls _ a pick,controls_consistent (wiring F) a pick (order F),controls_full _ _ pick chosen⟩

theorem geometry (F : Formula n) :
    (panel F).length=n+1+literalCount F ∧
    Size (n+1) F.length (allOccurrences F).length=n+F.length+literalCount F+2 ∧
    (demand F).card=2 ∧ ∀a∈panel F,a.left.card=2 ∧ a.right.card=2 := by
  refine ⟨?_,?_,target_two _ _ (by omega),two_sites _ _ (List.nodup_finRange _)⟩
  · simp [panel,order,slots,occurrences_length]
  · unfold Size
    rw [occurrences_length]
    omega

end PhysicalPnp.ClauseTwoTerminal
