import PhysicalPnp.ClauseTwoTerminalMultiplicitySelections

/-! Count the simultaneous words of the actual two-terminal CNF compiler.
The dummy supplies two distinct root records. At an ordinary assignment,
each satisfied clause with t true occurrence positions contributes 2^(t−1).
Repeated literals retain their own occurrence switches. -/
namespace PhysicalPnp.ClauseTwoTerminal.Multiplicity

open ClauseSyndrome (Choice)
open LocalReferenceSpin (Formula literal allOccurrences)
open scoped BigOperators

private theorem nonempty_iff (W : Wiring v c q) (a : Fin v→Bool) :
    (∀j,(available W a j).Nonempty) ↔ Served W a := by simp [available,Served,Finset.Nonempty]

theorem selection_count (W : Wiring v c q) (a : Fin v→Bool) : Nat.card (Selections W a)=
    if ∀j,(available W a j).Nonempty then 2^((∑j,(available W a j).card)-c) else 0 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [←Nat.card_eq_fintype_card,pick_card]
  by_cases ok : ∀j,(available W a j).Nonempty
  · rw [if_pos ok]
    simp only [ok,if_true,Finset.prod_pow_eq_pow_sum]
    congr 1
    have total : (∑j,((available W a j).card-1))+c=∑j,(available W a j).card := by
      calc
        _ = (∑j,((available W a j).card-1))+∑_j : Fin c,1 := by simp
        _ = _ := by
          rw [←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _; have pos:=Finset.card_pos.mpr (ok i); omega
    omega
  · rw [if_neg ok]
    push_neg at ok
    obtain ⟨i,no⟩:=ok
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [no]

theorem all_literals (F : Formula n) : (allOccurrences F).map (literal F)=F.flatten := by
  have one (j : Fin F.length) : ((List.finRange F[j].length).map (Sigma.mk j)).map (literal F)=F.get j := by
    rw [List.map_map,←List.ofFn_eq_map]
    exact List.ofFn_get _
  unfold allOccurrences
  rw [List.map_flatMap]
  simp only [one]
  change (List.finRange F.length).flatMap F.get=F.flatten
  rw [List.flatMap_def,←List.ofFn_eq_map,List.ofFn_get]

/-- Sum over the actual input occurrence positions, preserving duplicate
literals and the source polarity. -/
theorem available_count (F : Formula n) (a : Fin (n+1)→Bool) :
    (∑j,(available (wiring F) a j).card)=F.flatten.countP (fun l=>a l.1.succ == l.2) := by
  let W:=wiring F
  let p (k : Fin (allOccurrences F).length) := decide (a (W k).variableId≠(W k).blocked)
  have each : (∑j,(available W a j).card)=(List.finRange (allOccurrences F).length).countP p := by
    rw [count_fin]
    simp only [available,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases opened : a (W k).variableId≠(W k).blocked <;> simp [p,opened]
  rw [each,←all_literals,List.countP_map]
  have eq : (List.finRange (allOccurrences F).length).map (address F)=allOccurrences F := by
    rw [←List.ofFn_eq_map]; exact List.ofFn_get _
  conv_rhs => rw [←eq,List.countP_map]
  congr 1
  funext k
  change decide (a (literal F (address F k)).1.succ≠!(literal F (address F k)).2)=(a _ == _)
  cases a (literal F (address F k)).1.succ <;> cases (literal F (address F k)).2 <;> rfl

theorem fixed (F : Formula n) (a : Fin (n+1)→Bool) : Nat.card (Selections (wiring F) a)=
    if F.eval (fun i=>a i.succ) then 2^(F.flatten.countP (fun l=>a l.1.succ == l.2)-F.length) else 0 := by
  rw [selection_count,available_count]
  have eq:=(nonempty_iff (wiring F) a).trans (served_formula F a)
  split <;> rename_i h
  · simp [eq.mp h]
  · simp [show F.eval (fun i=>a i.succ)=false from Bool.eq_false_iff.mpr (fun yes=>h (eq.mpr yes))]

/-- All distinct literal positions, even repeated copies in one clause,
contribute to the exponent. The sum ranges over the original declared bits. -/
theorem common_count (F : Formula n) : Nat.card {zs : List Pins.Row // Pins.Common (publish F) zs}=
    2*∑a : Fin n→Bool,if F.eval a then 2^(F.flatten.countP (fun l=>a l.1 == l.2)-F.length) else 0 := by
  classical
  rw [←Nat.card_congr (commonEquiv F),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [←Nat.card_eq_fintype_card,fixed]
  let value (a : Fin n→Bool) := if F.eval a then 2^(F.flatten.countP (fun l=>a l.1 == l.2)-F.length) else 0
  change (∑a : Fin (n+1)→Bool,value (fun i=>a i.succ))=2*∑a,value a
  rw [←(Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).sum_comp (fun a=>value (fun i=>a i.succ)),Fintype.sum_prod_type,
    Fintype.sum_bool,two_mul]
  rfl

end PhysicalPnp.ClauseTwoTerminal.Multiplicity
