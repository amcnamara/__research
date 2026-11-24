import PhysicalPnp.ClauseLinearFoldSearch

/-! Every nonempty output of the public six-clause compiler contains a
certified fold, even when a source variable repeats. Distinct source blocks
have disjoint private names. -/
namespace PhysicalPnp.ClauseLinearFold

open Std.Sat (CNF)
open ClauseOccurrenceCycle (Source)
open ClauseLinearCover (data aux mount formula)

def planted (A : Source n m) (k : Fin m) : Pattern (n+m*4) :=
  ⟨fun j=>(data m (A k j).1,(A k j).2),aux n k⟩

theorem planted_rows (A : Source n m) (k : Fin m) : rows (planted A k)=List.ofFn (mount A k) := by
  simp only [rows,ClauseLinearForcer.formula,CNF.relabel,List.map_ofFn]
  rfl

theorem row_width (p : Pattern n) (c : Clause n) (hc : c∈rows p) : c.length=3 := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  exact List.length_map ..

theorem touches_iff (p : Pattern n) (c : Clause n) : touches p c=true ↔ ∃l∈c,∃j,p.hidden j=l.1 := by
  simp [touches,privateIndex,List.any_eq_true]

theorem planted_well (A : Source n m) (k : Fin m) : WellFormed (planted A k) := by
  constructor
  · intro i j eq
    exact congrArg Prod.snd (Sum.inr.inj ((ClauseLinearCover.index n m).injective eq))
  · intro i j eq
    have bad : (Sum.inl (A k i).1 : Fin n ⊕ (Fin m × Fin 4))=.inr (k,j) := (ClauseLinearCover.index n m).injective eq
    cases bad

private theorem group (A : Source n m) (k i : Fin m) (j : Fin 6) :
    touches (planted A k) (mount A i j)=decide (i=k) := by
  apply Bool.eq_iff_iff.mpr
  rw [touches_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨l,hl,t,eq⟩
    change l∈[_,_,_] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · have bad : (Sum.inr (k,t) : Fin n ⊕ (Fin m × Fin 4))=.inl (A i (ClauseLinearForcer.port j)).1 :=
        (ClauseLinearCover.index n m).injective eq
      cases bad
    · exact (congrArg Prod.fst (Sum.inr.inj ((ClauseLinearCover.index n m).injective eq))).symm
    · exact (congrArg Prod.fst (Sum.inr.inj ((ClauseLinearCover.index n m).injective eq))).symm
  · rintro rfl
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(ClauseLinearForcer.first j).1,rfl⟩

private theorem keep_one [DecidableEq α] (xs : List α) (k : α) (f : α→List β) (simple : xs.Nodup) :
    xs.flatMap (fun i=>if i=k then f i else [])=(if k∈xs then f k else []) := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp simple
    by_cases eq : h=k
    · subst h; simp [ih nd,fresh]
    · simp [eq,Ne.symm eq,ih nd]

theorem planted_inside (A : Source n m) (k : Fin m) : inside (planted A k) (formula A)=rows (planted A k) := by
  have filtered (g : Fin m) : (List.ofFn (mount A g)).filter (touches (planted A k))=
      if g=k then List.ofFn (mount A g) else [] := by
    by_cases eq : g=k
    · rw [if_pos eq,List.filter_eq_self]
      rintro _ member
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
      simp [group,eq]
    · rw [if_neg eq,List.filter_eq_nil_iff]
      rintro _ member
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
      simp [group,eq]
  simp only [inside,formula,List.filter_flatMap,filtered,keep_one _ _ _ (List.nodup_finRange _),List.mem_finRange,
    if_true,planted_rows]

theorem compiled_check (A : Source n m) (k : Fin m) : check (formula A) (planted A k)=true := by
  rw [check_iff,planted_inside]
  have matchSelf (c) (hc : c∈rows (planted A k)) : ∃d∈rows (planted A k),sameRow c d=true :=
    ⟨c,hc,by simp [sameRow,row_width _ _ hc]⟩
  exact ⟨planted_well A k,by simp [planted_rows],matchSelf,matchSelf⟩

theorem compiled (A : Source n m) (nonempty : 0<m) : (discover (formula A)).isSome=true :=
  complete _ (planted A ⟨0,nonempty⟩) (compiled_check ..)

end PhysicalPnp.ClauseLinearFold
