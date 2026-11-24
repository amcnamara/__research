import PhysicalPnp.ClauseTwoTerminalGroups

/-! The two labels of a used variable are distinct even when it appears in
only one polarity. The unmentioned dummy has a single label. -/
namespace PhysicalPnp.ClauseTwoTerminal.Groups

open ClauseSyndrome (Signal)
open LocalReferenceSpin (Formula Occ allOccurrences literal)
open scoped symmDiff

theorem root_same (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup) (i : Fin v) :
    atRoot W ids i true=atRoot W ids i false ↔ ∀k∈ids,(W k).variableId≠i := by
  have split : atRoot W ids i true=atRoot W ids i false ↔ tip W ids i true=tip W ids i false := by
    constructor
    · intro eq
      have cancel := congrArg (fun s : Signal (Size v c q)=>({port q (variableStage c i).castSucc}:Signal _) ∆ s) eq
      simpa [atRoot,edge] using cancel
    · intro eq; simp [atRoot,eq]
  rw [split]
  clear split
  induction ids with
  | nil=>simp [tip]
  | cons k ks ih=>
    obtain ⟨fresh,no⟩ := List.nodup_cons.mp nd
    by_cases here : (W k).variableId=i
    · cases b : (W k).blocked <;>
        simp [tip,here,b,(fresh_tip W ks k fresh i true),(fresh_tip W ks k fresh i false).symm]
    · simp [tip,here,Ne.symm here,ih no]

theorem dummy (F : Formula n) : atRoot (wiring F) (order F) 0 true=atRoot (wiring F) (order F) 0 false := by
  apply (root_same _ _ (List.nodup_finRange _) _).mpr
  intro k _
  exact Fin.succ_ne_zero _

theorem used (F : Formula n) (i : Fin n) (o : Occ F) (mentioned : (literal F o).1=i) :
    atRoot (wiring F) (order F) i.succ true ≠ atRoot (wiring F) (order F) i.succ false := by
  intro same
  obtain ⟨k,loc⟩ := List.mem_iff_get.mp (ClauseMatchedPairs.mem_occurrence F o)
  have missing := (root_same _ _ (List.nodup_finRange _) _).mp same k (List.mem_finRange _)
  apply missing
  change (literal F ((allOccurrences F).get k)).1.succ=i.succ
  rw [loc,mentioned]

end PhysicalPnp.ClauseTwoTerminal.Groups
