import PhysicalPnp.ClauseTriplePins
import PhysicalPnp.ParityGuardFormula

/-! Clamp only the indicated data sites on the fixed positive-weight parity
board. The guard, all other spins and all weights are free of query pins.
Every program has an unpinned solution and the smaller pin tests all pass. -/
namespace PhysicalPnp.ClauseTriplePins

def addresses (S : Finset (Fin n)) : Finset (Fin (n+1)) := S.map (Fin.succEmb n)

def BoardFeasible (P : Program n 3) (S : Finset (Fin n)) :=
  ∃v : Fin (n+1)→Bool,ParityGuardFormula.value (formula P) v=0 ∧ ∀j∈addresses S,v j=false

theorem addresses_card (S : Finset (Fin n)) : (addresses S).card=S.card := Finset.card_map _

theorem guard_free (S : Finset (Fin n)) : 0∉addresses S := ParityGuard.zero_not_lift S

theorem board_iff (P : Program n 3) (S : Finset (Fin n)) : BoardFeasible P S ↔ Feasible (formula P) S := by
  have narrow (c) (mem : c∈formula P) : c.length≤3 := (width P c mem).le
  constructor
  · rintro ⟨v,zero,pins⟩
    refine ⟨Fin.tail v,((ParityGuardFormula.zero_iff _ narrow v).mp zero).2,fun i mem=>?_⟩
    exact pins i.succ (Finset.mem_map.mpr ⟨i,mem,rfl⟩)
  · rintro ⟨x,sat,clamps⟩
    refine ⟨Fin.cons true x,(ParityGuardFormula.zero_iff _ narrow _).mpr (by simpa using sat),?_⟩
    intro j mem
    obtain ⟨i,inside,rfl⟩ := Finset.mem_map.mp mem
    exact clamps i inside

theorem board_query (P : Program n 3) (s : Position n 3) : BoardFeasible P s.val ↔ P s=false :=
  (board_iff ..).trans (query_iff P s)

theorem board_smaller (P : Program n 3) (S : Finset (Fin n)) (small : S.card<3) : BoardFeasible P S :=
  (board_iff ..).mpr (smaller P S small)

theorem board_unpinned (P : Program n 3) : BoardFeasible P ∅ := board_smaller P ∅ (by simp)

/-- The data assignment used to answer the query can be constructed directly. -/
theorem board_witness (P : Program n 3) (s : Position n 3) :
    ParityGuardFormula.value (formula P) (Fin.cons true (completion s.val))=0 ↔ P s=false := by
  rw [ParityGuardFormula.zero_iff _ (fun c h=>(width P c h).le),Fin.cons_zero,Fin.tail_cons]
  simp only [true_and]
  exact ((completion_iff P s.val).trans (feasible_iff P s.val).symm).trans (query_iff P s)

theorem board_budget (P : Program n 3) :
    (formula P).length≤n.choose 3 ∧
    (∑e,ParityGuardFormula.magnitude (formula P) e)≤1+4*(n+1)^3*(8*n.choose 3+1) := by
  refine ⟨clause_budget P,(ParityGuardFormula.magnitude_budget _ (fun c h=>(width P c h).le)).2.trans ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 (clause_budget P)) 1

end PhysicalPnp.ClauseTriplePins
