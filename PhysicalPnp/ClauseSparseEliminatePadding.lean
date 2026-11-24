import PhysicalPnp.ClauseSparseEliminateSweep
import PhysicalPnp.ClauseEvenPadDegree
import PhysicalPnp.ClauseLocalBlocksPresentation

/-! All seven private names in every neutral five-row block are removed
by one ordinary sparse-pivot sweep. The conclusion survives arbitrary
coordinate sign choices, variable bijections, clause ordering, and literal
ordering. -/
namespace PhysicalPnp.ClauseSparseEliminate

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (Presentation)

def gauge {α : Type*} (g : α → Bool) (F : CNF α) : CNF α :=
  F.map (fun c => c.map (fun l => (l.1, l.2 ^^ g l.1)))

private theorem map_charge {α β : Type*} (f : α×Bool → β×Bool) (F : CNF α) (w : β×Bool → ℕ) :
    charge 0 w (F.map (List.map f)) = charge 0 (w ∘ f) F := by
  simp [charge, rowCost, List.map_map, Function.comp_def]

theorem gauge_occurrences {α : Type*} [DecidableEq α] (F : CNF α) (g : α → Bool) (i : α) (b : Bool) :
    occurrences (gauge g F) i b = occurrences F i (b ^^ g i) := by
  rw [occurrences, gauge, map_charge, occurrences]
  congr 1
  funext l
  obtain ⟨k,s⟩ := l
  by_cases eq : k=i
  · subst k; cases hg : g i <;> cases s <;> cases b <;> simp [weight,Function.comp_def,hg]
  · simp [weight,Function.comp_def,eq]

theorem renamed_occurrences {α β : Type*} [DecidableEq α] [DecidableEq β] (F : CNF α)
    (e : α ↪ β) (i : α) (b : Bool) : occurrences (F.relabel e) (e i) b = occurrences F i b := by
  unfold occurrences CNF.relabel CNF.Clause.relabel
  rw [map_charge]
  congr 1
  funext l
  rcases l with ⟨k,s⟩
  simp [weight]

theorem presented_occurrences (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (i : Fin n) (b : Bool) : occurrences G (e i) b = occurrences F i b := by
  obtain ⟨H,outer,rows⟩ := p
  have reorder : occurrences (F.relabel e) (e i) b = occurrences H (e i) b := by
    exact (outer.map (fun c => 0 + rowCost (weight (e i,b)) c)).sum_eq
  have reorder' : occurrences H (e i) b = occurrences G (e i) b := by
    clear outer reorder
    induction rows with
    | nil => rfl
    | cons row _ ih =>
      change 0+rowCost (weight (e i,b)) _ + _ = 0+rowCost (weight (e i,b)) _ + _
      rw [show rowCost (weight (e i,b)) _ = rowCost (weight (e i,b)) _ from
        (row.map (weight (e i,b))).sum_eq]
      exact congrArg (HAdd.hAdd (0+rowCost (weight (e i,b)) _)) ih
  exact (reorder.trans reorder').symm.trans (renamed_occurrences F e.toEmbedding i b)

theorem degree_split (F : Formula n) (i : Fin n) :
    occurrences F i false + occurrences F i true = ClauseLinearFold.degree F i := by
  have row (c : CNF.Clause (Fin n)) : rowCost (weight (i,false)) c + rowCost (weight (i,true)) c =
      ClauseLinearFold.countRow i c := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      rcases l with ⟨k,b⟩
      by_cases eq : k=i <;> cases b <;>
        simp [rowCost, weight, ClauseLinearFold.countRow, List.count_cons, eq] at ih ⊢ <;> omega
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change (0+rowCost _ c+occurrences cs i false)+(0+rowCost _ c+occurrences cs i true) =
      ClauseLinearFold.countRow i c + ClauseLinearFold.degree cs i
    have localCount := row c
    omega

private theorem present_pos {α : Type*} [DecidableEq α] {F : CNF α} {i : α} {b : Bool}
    (present : ∃ c∈F,(i,b)∈c) : 0 < occurrences F i b := by
  apply lt_of_lt_of_le _ (rowCount_le F i b)
  simpa [rowCount,List.countP_pos_iff] using present

theorem private_once (F : Formula n) (k : ClauseEvenPad.Key n) (j : Fin 7) (b : Bool) :
    occurrences (ClauseEvenPad.formula F) (ClauseEvenPad.privateSite k j) b ≤ 1 := by
  have total := degree_split (ClauseEvenPad.formula F) (ClauseEvenPad.privateSite k j)
  rw [ClauseEvenPad.degree_private] at total
  by_cases on : ClauseEvenPad.active F k=true
  · rw [if_pos on] at total
    have live := (ClauseEvenPad.mem_keys F k).mpr on
    have yes := present_pos (ClauseEvenPad.mixed_private F k j live true)
    have no := present_pos (ClauseEvenPad.mixed_private F k j live false)
    cases b <;> omega
  · rw [if_neg on] at total
    cases b <;> omega

/-- The algorithm scans dense public names and receives none of the private indexing as input. -/
theorem presented_private_gone (F : Formula n) (g : Fin (ClauseEvenPad.sites n) → Bool)
    (e : Fin (ClauseEvenPad.sites n) ≃ Fin m) (G : Formula m)
    (p : Presentation e (gauge g (ClauseEvenPad.formula F)) G)
    (k : ClauseEvenPad.Key n) (j : Fin 7) (b : Bool) :
    occurrences (prepare G).residual (e (ClauseEvenPad.privateSite k j)) b = 0 := by
  apply clears (List.finRange m) G _ (List.mem_finRange _)
  intro sign
  rw [presented_occurrences e _ G p, gauge_occurrences]
  exact private_once F k j _

/-- On an isolated five-row block the seven private pivots remove the entire block. -/
theorem empty_block : ∀ s : Bool,
    (sweep (List.ofFn (Fin.succ : Fin 7 → Fin 8)) (ClauseEvenPad.block s)).residual = [] := by
  decide +kernel

end PhysicalPnp.ClauseSparseEliminate
