import PhysicalPnp.ClauseTwoTerminalFlow

/-! In an odd variable stage the root must choose a lane. In an odd clause
stage some occurrence switch must take its clause edge. A single designated
true occurrence per clause suffices in the other direction. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Choice)
open ClauseMatchedPairs.Syndrome (combined)
open scoped symmDiff

@[simp] theorem var_eq {i j : Fin v} : variableStage c i=variableStage c j ↔ i=j :=
  (Fin.castAddEmb c).injective.eq_iff
@[simp] theorem clause_eq {i j : Fin c} : clauseStage v i=clauseStage v j ↔ i=j :=
  (Fin.natAddEmb v).injective.eq_iff
@[simp] theorem var_ne_clause (i : Fin v) (j : Fin c) : variableStage c i≠clauseStage v j := by
  intro e
  have eq : i.val=v+j.val := congrArg Fin.val e
  omega

private theorem hit_some (f : A→Signal r) (ids : List A) (j : Fin r) (m : j∈combined f ids) :
    ∃i∈ids, j∈f i := by
  induction ids with
  | nil => simp [combined] at m
  | cons k ks ih =>
    by_cases h : j∈f k
    · exact ⟨k,List.mem_cons_self,h⟩
    · obtain ⟨i,mem,ok⟩ := ih (by simpa [combined,Finset.mem_symmDiff,h] using m)
      exact ⟨i,List.mem_cons_of_mem _ mem,ok⟩

private theorem one_hit (f : A→Signal r) (ids : List A) (nd : ids.Nodup) (j : Fin r) (u : A)
    (unique : ∀i∈ids, j∈f i ↔ i=u) : j∈combined f ids ↔ u∈ids := by
  induction ids with
  | nil => simp [combined]
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := ih tail (fun t ht=>unique t (List.mem_cons_of_mem _ ht))
    rw [combined,Finset.mem_symmDiff,h,unique k List.mem_cons_self,List.mem_cons]
    by_cases eq : k=u <;> simp_all [eq_comm]

theorem split_marks (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) (ids : List (Fin q)) :
    marks W x y ids=combined (fun k=>rightMark W k (y k)) ids ∆ rootMarks c x := by
  induction ids with
  | nil => simp [marks,combined]
  | cons k ks ih => simp [marks,combined,ih,symmDiff_assoc]

private theorem root_off_clause (x : Fin v→Choice) (j : Fin c) : clauseStage v j∉rootMarks c x := by
  intro h
  obtain ⟨i,_,m⟩ := hit_some _ _ _ h
  change clauseStage v j∈(if x i=.off then ∅ else {variableStage c i}) at m
  split at m <;> simp_all [(var_ne_clause _ _).symm]

private theorem extra_off_var (W : Wiring v c q) (y : Fin q→Choice) (ids : List (Fin q)) (i : Fin v) :
    variableStage c i∉combined (fun k=>rightMark W k (y k)) ids := by
  intro h
  obtain ⟨k,_,m⟩ := hit_some _ _ _ h
  by_cases chosen : y k=.right <;> simp [rightMark,chosen] at m

theorem active (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) (ids : List (Fin q))
    (full : marks W x y ids=Finset.univ) (i : Fin v) : x i≠.off := by
  have h : variableStage c i∈marks W x y ids := full ▸ Finset.mem_univ _
  rw [split_marks] at h
  have root : variableStage c i∈rootMarks c x := by simpa [Finset.mem_symmDiff,extra_off_var] using h
  obtain ⟨j,_,on⟩ := hit_some _ _ _ root
  change variableStage c i∈(if x j=.off then ∅ else {variableStage c j}) at on
  split at on
  · simp at on
  · simpa [show i=j from by simpa using on] using ‹x j≠.off›

theorem clause_used (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) (ids : List (Fin q))
    (full : marks W x y ids=Finset.univ) (j : Fin c) : ∃k∈ids, (W k).clauseId=j ∧ y k=.right := by
  have h : clauseStage v j∈marks W x y ids := full ▸ Finset.mem_univ _
  rw [split_marks] at h
  have ex := hit_some (fun k=>rightMark W k (y k)) ids _ (by
    simpa [Finset.mem_symmDiff,root_off_clause] using h : clauseStage v j∈_)
  obtain ⟨k,hk,m⟩ := ex
  by_cases chosen : y k=.right
  · exact ⟨k,hk,(by simpa [rightMark,chosen] using m : j=(W k).clauseId).symm,chosen⟩
  · simp [rightMark,chosen] at m

@[simp] theorem side_eq (a b : Bool) : side a=side b ↔ a=b := by cases a <;> cases b <;> decide

def polarity (k : Choice) : Bool := decide (k=.left)

theorem side_polarity (k : Choice) (h : k≠.off) : side (polarity k)=k := by
  cases k <;> simp_all [side,polarity]

def Served (W : Wiring v c q) (a : Fin v→Bool) :=
  ∀j : Fin c, ∃k : Fin q, (W k).clauseId=j ∧ a (W k).variableId≠(W k).blocked

theorem decode (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) (ids : List (Fin q))
    (ok : consistent W ids x y) (full : marks W x y ids=Finset.univ) : Served W (polarity ∘ x) := by
  intro j
  obtain ⟨k,hk,cj,on⟩ := clause_used W x y ids full j
  refine ⟨k,cj,?_⟩
  intro bad
  have wrong := side_polarity _ (active W x y ids full (W k).variableId)
  have match_ : x (W k).variableId=side (W k).blocked := wrong.symm.trans (congrArg side bad)
  have left := (ok k hk).mpr (by simp [enabled,match_])
  simp [on] at left

def controls (W : Wiring v c q) (a : Fin v→Bool) (pick : Fin c→Fin q) (k : Fin q) : Choice :=
  if a (W k).variableId=(W k).blocked then .left
  else if pick (W k).clauseId=k then .right else .off

theorem controls_consistent (W : Wiring v c q) (a : Fin v→Bool) (pick : Fin c→Fin q) (ids : List (Fin q)) :
    consistent W ids (side ∘ a) (controls W a pick) := by
  intro k _
  by_cases h : a (W k).variableId=(W k).blocked <;> by_cases use : pick (W k).clauseId=k <;>
    simp [controls,enabled,h,use]

theorem controls_full (W : Wiring v c q) (a : Fin v→Bool) (pick : Fin c→Fin q)
    (chosen : ∀j, (W (pick j)).clauseId=j ∧ a (W (pick j)).variableId≠(W (pick j)).blocked) :
    marks W (side ∘ a) (controls W a pick) (List.finRange q)=Finset.univ := by
  rw [split_marks]
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  refine Fin.addCases (fun i=>?_) (fun h=>?_) j
  · change variableStage c i∈_
    rw [Finset.mem_symmDiff]
    right
    refine ⟨?_,extra_off_var W (controls W a pick) (List.finRange q) i⟩
    apply (one_hit _ _ (List.nodup_finRange _) (variableStage c i) i ?_).mpr (List.mem_finRange _)
    intro k _
    change variableStage c i∈(if side (a k)=.off then ∅ else {variableStage c k}) ↔ k=i
    cases s : a k <;> simp [side,eq_comm]
  · change clauseStage v h∈_
    rw [Finset.mem_symmDiff]
    left
    refine ⟨?_,root_off_clause (side ∘ a) h⟩
    apply (one_hit _ _ (List.nodup_finRange _) (clauseStage v h) (pick h) ?_).mpr (List.mem_finRange _)
    intro k _
    constructor
    · intro hit
      by_cases bad : a (W k).variableId=(W k).blocked
      · simp [controls,rightMark,bad] at hit
      · by_cases yes : pick (W k).clauseId=k
        · have eq : h=(W k).clauseId := by simpa [controls,rightMark,bad,yes] using hit
          rw [eq,yes]
        · simp [controls,rightMark,bad,yes] at hit
    · rintro rfl
      obtain ⟨where_,good⟩ := chosen h
      simp [controls,rightMark,good,where_]

end PhysicalPnp.ClauseTwoTerminal
