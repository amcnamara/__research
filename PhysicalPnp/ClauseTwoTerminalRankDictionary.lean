import PhysicalPnp.ClauseTwoTerminalRootLabels
import PhysicalPnp.ClauseSyndromeTransversalConnected

/-! Count the actual distinct nonzero rail labels of the two-terminal wiring.
Each variable has a primary label and has a second label exactly when used.
Occurrence splices have distinct private labels. Each mentioned clause adds
one shared label, with no contribution from an unmentioned clause. -/
namespace PhysicalPnp.ClauseTwoTerminal.Rank

open ClauseSyndrome (Cell Signal columns)
open ClauseSyndrome.Independent (basis)
open Groups (splits)

def active (W : Wiring v c q) (ks : List (Fin q)) :=
  (ks.map fun k=>(W k).variableId).dedup

def mentioned (W : Wiring v c q) (ks : List (Fin q)) :=
  (ks.map fun k=>(W k).clauseId).dedup

def clauseRows (W : Wiring v c q) (ks : List (Fin q)) :=
  (mentioned W ks).map fun j=>stageEdge q (clauseStage v j)

def primary (W : Wiring v c q) (ks : List (Fin q)) :=
  (List.finRange v).map fun i=>atRoot W ks i true

def secondary (W : Wiring v c q) (ks : List (Fin q)) :=
  (active W ks).map fun i=>atRoot W ks i false

def labels (W : Wiring v c q) (ks : List (Fin q)) :=
  (primary W ks ++ secondary W ks) ++ (splits W ks ++ clauseRows W ks)

@[simp] theorem mem_active (W : Wiring v c q) (ks : List (Fin q)) (i : Fin v) :
    i∈active W ks ↔ ∃k∈ks,(W k).variableId=i := by simp [active]

@[simp] theorem mem_mentioned (W : Wiring v c q) (ks : List (Fin q)) (i : Fin c) :
    i∈mentioned W ks ↔ ∃k∈ks,(W k).clauseId=i := by simp [mentioned]

theorem mem_clauseRows (W : Wiring v c q) (ks : List (Fin q)) (s : Signal (Size v c q)) :
    s∈clauseRows W ks ↔ ∃k∈ks,stageEdge q (clauseStage v (W k).clauseId)=s := by
  simp [clauseRows]

@[simp] theorem splits_length (W : Wiring v c q) (ks : List (Fin q)) : (splits W ks).length=ks.length := by
  induction ks with | nil=>rfl | cons k ks ih=>simp [splits,ih]

private theorem split_entry (W : Wiring v c q) (ks : List (Fin q)) (s : Signal (Size v c q))
    (m : s∈splits W ks) : ∃k tail,s=splitEdge W k tail := by
  induction ks with
  | nil=>simp [splits] at m
  | cons k ks ih=>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨k,ks,rfl⟩
    · exact ih h

theorem mem_columns (W : Wiring v c q) (ks : List (Fin q)) (s : Signal (Size v c q)) :
    s∈columns (cells W ks) ↔ (∃i b,atRoot W ks i b=s) ∨ s∈splits W ks ∨ s∈clauseRows W ks := by
  have roots : s∈columns ((List.finRange v).map (rootCell W ks)) ↔ ∃i b,atRoot W ks i b=s := by
    constructor
    · intro h
      obtain ⟨z,hz,which⟩:=List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz
      rcases List.mem_cons.mp which with l|r
      · exact ⟨i,true,l.symm⟩
      · exact ⟨i,false,(List.mem_singleton.mp r).symm⟩
    · rintro ⟨i,b,rfl⟩
      apply List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩
      cases b <;> simp [rootCell]
  have events (js : List (Fin q)) : s∈columns (occurrences W js) ↔ s∈splits W js ∨ s∈clauseRows W js := by
    simp only [mem_clauseRows]
    induction js with
    | nil=>simp [columns,occurrences,splits]
    | cons k js ih=>
      change s∈splitEdge W k js::stageEdge q (clauseStage v (W k).clauseId)::columns (occurrences W js) ↔ _
      simp only [splits,List.mem_cons,ih]
      constructor
      · rintro (l|h|h|⟨j,h,e⟩)
        · exact Or.inl (Or.inl l)
        · exact Or.inr ⟨k,Or.inl rfl,h.symm⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨j,Or.inr h,e⟩
      · rintro ((h|h)|⟨j,h|h,e⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · subst j; exact Or.inr (Or.inl e.symm)
        · exact Or.inr (Or.inr (Or.inr ⟨j,h,e⟩))
  unfold cells columns
  rw [List.flatMap_append,List.mem_append]
  exact or_congr roots (events ks)

theorem mem_rootRows (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) (s : Signal (Size v c q)) :
    s∈primary W ks++secondary W ks ↔ ∃i b,atRoot W ks i b=s := by
  constructor
  · intro h
    rcases List.mem_append.mp h with p|e
    · obtain ⟨i,_,eq⟩:=List.mem_map.mp p; exact ⟨i,true,eq⟩
    · obtain ⟨i,_,eq⟩:=List.mem_map.mp e; exact ⟨i,false,eq⟩
  · rintro ⟨i,b,rfl⟩
    have p : atRoot W ks i true∈primary W ks := List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
    cases b with
    | true=>exact List.mem_append_left _ p
    | false=>
      by_cases h : i∈active W ks
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,h,rfl⟩)
      · have eq:=(Groups.root_same W ks nd i).mpr fun k m e=>h ((mem_active ..).mpr ⟨k,m,e⟩)
        exact eq ▸ List.mem_append_left _ p

theorem dictionary (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) :
    (labels W ks).toFinset=(basis (cells W ks)).toFinset := by
  ext s
  simp only [List.mem_toFinset,ClauseSyndrome.Independent.mem_basis]
  have same : s∈labels W ks ↔ s∈columns (cells W ks) := by
    rw [labels,List.mem_append,mem_rootRows W ks nd,List.mem_append,mem_columns]
  rw [same]
  constructor
  · intro h; refine ⟨h,?_⟩
    obtain ⟨z,hz,side⟩:=List.mem_flatMap.mp h
    have sz:=two_sites W ks nd z hz
    rcases List.mem_cons.mp side with l|r
    · intro eq; rw [←l,eq,Finset.card_empty] at sz; omega
    · have e:=List.mem_singleton.mp r
      intro eq; rw [←e,eq,Finset.card_empty] at sz; omega
  · exact And.left

theorem distinct (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) : (labels W ks).Nodup := by
  have roots : (primary W ks++secondary W ks).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange v).map (fun _ _ e=>Groups.separate_roots W ks _ _ _ _ e),
      (List.nodup_dedup _).map (fun _ _ e=>Groups.separate_roots W ks _ _ _ _ e),?_⟩
    intro s p b
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp p
    obtain ⟨j,used,eq⟩:=List.mem_map.mp b
    have e:=Groups.separate_roots W ks _ _ _ _ eq
    subst j
    obtain ⟨k,mem,hit⟩:=(mem_active ..).mp used
    exact (Groups.root_same W ks nd i).mp eq.symm k mem hit
  have late : (splits W ks++clauseRows W ks).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Groups.private_splices W ks nd,
      (List.nodup_dedup _).map (fun _ _ e=>(Groups.same_clause ..).mp e),?_⟩
    intro s sp cl
    obtain ⟨k,tail,rfl⟩:=split_entry W ks s sp
    obtain ⟨j,_,eq⟩:=List.mem_map.mp cl
    exact Groups.split_not_clause W k tail j eq.symm
  apply List.nodup_append.mpr ⟨roots,late,?_⟩
  intro s r l
  obtain ⟨i,b,rfl⟩:=(mem_rootRows W ks nd s).mp r
  rcases List.mem_append.mp l with sp|cl
  · obtain ⟨k,tail,eq⟩:=split_entry W ks _ sp
    exact Groups.root_not_split W ks tail i b k eq
  · obtain ⟨j,_,eq⟩:=List.mem_map.mp cl
    exact Groups.root_not_clause W ks i b j eq.symm

theorem label_count (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) :
    (basis (cells W ks)).length=v+(active W ks).length+ks.length+(mentioned W ks).length := by
  have size:=congrArg Finset.card (dictionary W ks nd)
  rw [List.toFinset_card_of_nodup (distinct W ks nd),
    List.toFinset_card_of_nodup (ClauseSyndrome.Independent.basis_nodup _)] at size
  simp [←size,labels,primary,secondary,clauseRows,Nat.add_assoc]

end PhysicalPnp.ClauseTwoTerminal.Rank
