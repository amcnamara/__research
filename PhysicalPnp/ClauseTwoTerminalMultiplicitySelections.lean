import PhysicalPnp.ClauseTwoTerminalMultiplicityWords
import PhysicalPnp.ClauseTwoTerminalMultiplicityOdd

/-! For each root assignment, failed literal occurrences have a forced left
switch. Every other occurrence chooses off or right. Exactly an odd subset
of the available occurrences must choose right in each clause. -/
namespace PhysicalPnp.ClauseTwoTerminal.Multiplicity

open ClauseSyndrome (Choice Signal)
open ClauseMatchedPairs.Syndrome (combined)
open scoped symmDiff
open private root_off_clause extra_off_var one_hit from PhysicalPnp.ClauseTwoTerminalStages

def rights (W : Wiring v c q) (y : Fin q→Choice) (j : Fin c) :=
  Finset.univ.filter fun k=>(W k).clauseId=j ∧ y k=.right

private theorem parity (f : A→Signal r) (xs : List A) (i : Fin r) :
    i∈combined f xs ↔ Odd (xs.countP fun a=>decide (i∈f a)) := by
  induction xs with
  | nil=>simp [combined]
  | cons a xs ih=>
    rw [combined,Finset.mem_symmDiff,List.countP_cons]
    by_cases hit : i∈f a <;> simp [hit,ih,Nat.odd_add_one]

theorem count_fin (p : Fin n→Bool) :
    (List.finRange n).countP p=(Finset.univ.filter fun i=>p i=true).card := by
  have eq : ((List.finRange n).filter p).toFinset=Finset.univ.filter (fun i=>p i=true) := by ext; simp
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),eq]

private theorem clause_hit (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) (j : Fin c) :
    clauseStage v j∈marks W x y (List.finRange q) ↔ Odd (rights W y j).card := by
  rw [split_marks,Finset.mem_symmDiff]
  simp only [root_off_clause,not_false_eq_true,and_true,false_and,or_false]
  rw [parity,count_fin]
  suffices eq : (Finset.univ.filter fun k=>decide (clauseStage v j∈rightMark W k (y k))=true)=rights W y j by rw [eq]
  ext k
  cases used : y k <;> simp [rightMark,rights,used,eq_comm]

theorem marked_iff (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) :
    marks W x y (List.finRange q)=Finset.univ ↔ (∀i,x i≠.off) ∧ ∀j,Odd (rights W y j).card := by
  constructor
  · intro full
    exact ⟨active W x y _ full,fun j=>(clause_hit W x y j).mp (full ▸ Finset.mem_univ _)⟩
  · rintro ⟨on,odd⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro s
    refine Fin.addCases (fun i=>?_) (fun j=>(clause_hit W x y j).mpr (odd j)) s
    change variableStage c i∈_
    rw [split_marks,Finset.mem_symmDiff]
    refine Or.inr ⟨?_,extra_off_var W y _ i⟩
    apply (one_hit _ _ (List.nodup_finRange _) _ i ?_).mpr (List.mem_finRange i)
    intro j _
    simp [on j,eq_comm]

def program (W : Wiring v c q) (a : Fin v→Bool) (pick : Selections W a) (k : Fin q) : Choice :=
  if a (W k).variableId=(W k).blocked then .left else if k∈(pick (W k).clauseId).val then .right else .off

private theorem program_right (W : Wiring v c q) (a : Fin v→Bool) (pick : Selections W a) (k : Fin q) :
    program W a pick k=.right ↔ k∈(pick (W k).clauseId).val := by
  by_cases found : k∈(pick (W k).clauseId).val
  · have active:=(Finset.mem_filter.mp ((pick _).property.1 found)).2.2
    simp [program,found,active]
  · by_cases bad : a (W k).variableId=(W k).blocked <;> simp [program,found,bad]

theorem program_rights (W : Wiring v c q) (a : Fin v→Bool) (pick : Selections W a) (j : Fin c) :
    rights W (program W a pick) j=(pick j).val := by
  ext k
  simp only [rights,Finset.mem_filter,Finset.mem_univ,true_and,program_right]
  constructor
  · rintro ⟨rfl,sel⟩; exact sel
  · intro sel
    have at_ := (Finset.mem_filter.mp ((pick j).property.1 sel)).2.1
    exact ⟨at_,at_ ▸ sel⟩

def physical (W : Wiring v c q) (a : Fin v→Bool) (pick : Selections W a) : Physical W := by
  refine ⟨(side ∘ a,program W a pick),(tally_iff W _ (List.nodup_finRange _) _ _ _).mpr ⟨?_,?_⟩⟩
  · intro k _
    by_cases eq : a (W k).variableId=(W k).blocked <;>
      by_cases sel : k∈(pick (W k).clauseId).val <;> simp [enabled,program,eq,sel]
  · apply (marked_iff W _ _).mpr ⟨?_,fun j=>(program_rights W a pick j).symm ▸ (pick j).property.2⟩
    intro i; cases h : a i <;> simp [side,h]

/-- The actual root settings preserve the dummy's sign just as they preserve
an ordinary variable's sign, even when the two rails have the same label. -/
noncomputable def assigned (W : Wiring v c q) : (Σa,Selections W a) ≃ Physical W := by
  apply Equiv.ofBijective (fun w=>physical W w.1 w.2)
  constructor
  · rintro ⟨a,p⟩ ⟨b,t⟩ equal
    have rootEq:=congrArg (fun w : Physical W=>w.val.1) equal
    have same : a=b := funext fun i=>(side_eq _ _).mp (congrFun rootEq i)
    subst b
    apply congrArg (Sigma.mk a)
    funext j
    apply Subtype.ext
    have rec:=congrArg (fun w : Physical W=>rights W w.val.2 j) equal
    exact (program_rights W a p j).symm.trans (rec.trans (program_rights W a t j))
  · rintro ⟨⟨x,y⟩,valid⟩
    obtain ⟨ok,full⟩:=(tally_iff W _ (List.nodup_finRange _) _ _ _).mp valid
    obtain ⟨on,odd⟩:=(marked_iff W x y).mp full
    let a:=polarity ∘ x
    have roots : side ∘ a=x := funext fun i=>side_polarity _ (on i)
    have left (k : Fin q) : y k=.left ↔ a (W k).variableId=(W k).blocked := by
      have h:=ok k (List.mem_finRange k)
      change y k=.left ↔ enabled W x k=true at h
      rw [←roots] at h
      simpa [enabled] using h
    let pick (j : Fin c) : Pick (available W a j) := ⟨rights W y j,by
      intro k h
      obtain ⟨cj,sel⟩:=(Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cj,fun eq=>by simpa [sel] using (left k).mpr eq⟩,odd j⟩
    refine ⟨⟨a,pick⟩,Subtype.ext (Prod.ext roots ?_)⟩
    funext k
    have sel : k∈(pick (W k).clauseId).val ↔ y k=.right := by simp [pick,rights]
    change program W a pick k=y k
    cases h : y k <;> simp [program,←left,sel,h]

noncomputable def commonEquiv (F : LocalReferenceSpin.Formula n) :
    (Σa,Selections (wiring F) a) ≃ Words (publish F) := (assigned _).trans (wordEquiv F)

end PhysicalPnp.ClauseTwoTerminal.Multiplicity
