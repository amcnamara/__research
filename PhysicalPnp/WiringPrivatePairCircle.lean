import PhysicalPnp.WiringPrivatePair
import PhysicalPnp.WiringCurveFactors

/-! At any partial stage of circle simplification, every remaining pair of
copy junctions passes the public test. Peeling it literally gives the next
stage, irrespective of the order of stations. -/
namespace PhysicalPnp.WiringPrivatePair.Circle

open SharingCircle (Order Site Triple data copy left right)
open WiringResidue (Wiring move hits)

def lock (i : Fin n) : Link (Site n) := ⟨data i,copy i,left i,right i⟩

def target (done : Finset (Fin n)) (i : Fin n) := if i∈done then data i else copy i

def main (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) : Triple (Site n) :=
  ⟨data i,data (e i),target done (σ i)⟩

def rows (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) : Wiring (Site n) :=
  main done e σ i :: (if i∈done then [] else [(lock i).row (data i),(lock i).row (copy i)])

def stage (done : Finset (Fin n)) (e σ : Order n) : Wiring (Site n) :=
  (List.finRange n).flatMap (rows done e σ)

private theorem not_other_left (l : Link V) : ¬ Other l (l.row l.keep) :=
  fun h=>h.1 (List.Perm.refl _)

private theorem not_other_right (l : Link V) : ¬ Other l (l.row l.other) :=
  fun h=>h.2 (List.Perm.refl _)

private theorem apart {l : Link V} {t : Triple V} (noU : l.u∉t.sites) : Other l t := by
  have no (a : V) : ¬Same t (l.row a) := fun h=>noU (h.mem_iff.mpr (by simp [Link.row,Triple.sites]))
  exact ⟨no _,no _⟩

private theorem separate (i j : Fin n) (e σ : Order n) (done : Finset (Fin n)) :
    left i∉(main done e σ j).sites ∧ right i∉(main done e σ j).sites := by
  by_cases h:σ j∈done <;> simp [main,target,h,Triple.sites,data,copy,left,right]

private theorem lock_separate (i j : Fin n) (ne : i≠j) (a : Site n) (ha : a=data j ∨ a=copy j) :
    left i∉((lock j).row a).sites ∧ right i∉((lock j).row a).sites := by
  rcases ha with rfl|rfl <;> simp [lock,Link.row,Triple.sites,data,copy,left,right,ne]

private theorem locks_mem (i : Fin n) (done : Finset (Fin n)) (remaining : i∉done) (e σ : Order n) :
    (lock i).row (data i)∈stage done e σ ∧ (lock i).row (copy i)∈stage done e σ := by
  constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨i,List.mem_finRange _,?_⟩ <;> simp [rows,remaining]

theorem eligible (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) (remaining : i∉done) :
    Eligible (stage done e σ) (lock i) := by
  obtain ⟨first,second⟩:=locks_mem i done remaining e σ
  refine ⟨by simp [Distinct,lock,data,copy,left,right],⟨_,first,List.Perm.refl _⟩,
    ⟨_,second,List.Perm.refl _⟩,?_⟩
  intro t mem other
  obtain ⟨j,_,found⟩:=List.mem_flatMap.mp mem
  by_cases hd:j∈done
  · have eq : t=main done e σ j := by simpa [rows,hd] using found
    subst t;exact separate i j e σ done
  · obtain h | h | h : t=main done e σ j ∨ t=(lock j).row (data j) ∨ t=(lock j).row (copy j) := by
      simpa [rows,hd] using found
    · subst t;exact separate i j e σ done
    · subst t
      by_cases ne:i=j
      · subst j;exact (not_other_left (lock i) other).elim
      · exact lock_separate i j ne _ (.inl rfl)
    · subst t
      by_cases ne:i=j
      · subst j;exact (not_other_right (lock i) other).elim
      · exact lock_separate i j ne _ (.inr rfl)

private theorem count_row (done : Finset (Fin n)) (e σ : Order n) (i j : Fin n) (v : Fin 4) (hv : v=2 ∨ v=3)
    (remaining : i∉done) : hits (rows done e σ j) (i,v)=if j=i then 2 else 0 := by
  by_cases eq:j=i
  · subst j;rcases hv with rfl|rfl <;> by_cases h:σ i∈done <;>
      simp [hits,rows,main,target,lock,Link.row,Triple.sites,remaining,h,data,copy,left,right,List.count_cons]
  · rcases hv with rfl|rfl <;> by_cases h:σ j∈done <;> by_cases hd:j∈done <;>
      simp [hits,rows,main,target,lock,Link.row,Triple.sites,hd,h,data,copy,left,right,List.count_cons,eq,Ne.symm eq]

private theorem count_aux (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) (v : Fin 4) (hv : v=2 ∨ v=3)
    (remaining : i∉done) : hits (stage done e σ) (i,v)=2 := by
  have each (ids : List (Fin n)) : hits (ids.flatMap (rows done e σ)) (i,v)=2*ids.count i := by
    induction ids with
    | nil=>rfl
    | cons j js ih=>
      rw [List.flatMap_cons,show hits (rows done e σ j++js.flatMap (rows done e σ)) (i,v)=
        hits (rows done e σ j) (i,v)+hits (js.flatMap (rows done e σ)) (i,v) by simp [hits],ih,count_row done e σ i j v hv remaining]
      by_cases eq:j=i <;> simp [List.count_cons,eq,Nat.mul_add,Nat.add_comm]
  simpa [stage] using each (List.finRange n)

theorem exact_lock (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) (remaining : i∉done) :
    Exact (stage done e σ) (lock i) :=
  ⟨eligible done e σ i remaining,count_aux done e σ i 2 (.inl rfl) remaining,
    count_aux done e σ i 3 (.inr rfl) remaining⟩

theorem detectable (done : Finset (Fin n)) (e σ : Order n) (i : Fin n) (remaining : i∉done) :
    (find (stage done e σ)).isSome=true := (find_iff _).mpr ⟨_,exact_lock done e σ i remaining⟩


@[simp] private theorem merge_data (i j : Fin n) : mergeName (lock i) (data j)=data j := by
  simp [mergeName,lock,data,copy]

@[simp] private theorem merge_copy (i j : Fin n) :
    mergeName (lock i) (copy j)=if j=i then data j else copy j := by
  by_cases eq:j=i <;> simp [mergeName,lock,data,copy,eq]

@[simp] private theorem merge_left (i j : Fin n) : mergeName (lock i) (left j)=left j := by
  simp [mergeName,lock,copy,left]

@[simp] private theorem merge_right (i j : Fin n) : mergeName (lock i) (right j)=right j := by
  simp [mergeName,lock,copy,right]

private theorem merge_main (i j : Fin n) (done : Finset (Fin n)) (e σ : Order n) :
    move (mergeName (lock i)) (main done e σ j)=main (insert i done) e σ j := by
  by_cases eq:σ j=i <;> by_cases hd:σ j∈done <;> simp_all [move,main,target]

private theorem step_rows (i j : Fin n) (done : Finset (Fin n)) (e σ : Order n) :
    residual (rows done e σ j) (lock i)=rows (insert i done) e σ j := by
  have keepMain : Other (lock i) (main done e σ j) := apart (separate i j e σ done).1
  by_cases eq:j=i
  · subst j
    have d : ¬ Other (lock i) ((lock i).row (data i)) := not_other_left _
    have c : ¬ Other (lock i) ((lock i).row (copy i)) := not_other_right _
    by_cases hd:i∈done <;> simp [rows,residual,keepMain,hd,d,c,merge_main]
  · have d : Other (lock i) ((lock j).row (data j)) := apart (lock_separate i j (Ne.symm eq) _ (.inl rfl)).1
    have c : Other (lock i) ((lock j).row (copy j)) := apart (lock_separate i j (Ne.symm eq) _ (.inr rfl)).1
    have still (a : Site n) (ha : a=data j ∨ a=copy j) :
        move (mergeName (lock i)) ((lock j).row a)=(lock j).row a := by
      rcases ha with rfl|rfl
      · change Triple.mk (mergeName (lock i) (data j)) (mergeName (lock i) (left j)) (mergeName (lock i) (right j))=⟨data j,left j,right j⟩
        simp
      · change Triple.mk (mergeName (lock i) (copy j)) (mergeName (lock i) (left j)) (mergeName (lock i) (right j))=⟨copy j,left j,right j⟩
        simp [eq]
    by_cases hd:j∈done <;> simp [rows,residual,hd,eq,keepMain,d,c,merge_main,still _ (.inl rfl),still _ (.inr rfl)]

theorem step (i : Fin n) (done : Finset (Fin n)) (e σ : Order n) :
    residual (stage done e σ) (lock i)=stage (insert i done) e σ := by
  unfold stage
  simp only [residual,List.filter_flatMap,List.map_flatMap]
  exact congrArg ((List.finRange n).flatMap ·) (funext (fun j=>step_rows i j done e σ))

/-- A name proposal only changes the wiring if its two observed rows and
the private occurrence checks all pass. -/
def checked [DecidableEq V] (W : Wiring V) : List (Link V) → Option (Wiring V)
  | []=>some W
  | l::ls=>if Exact W l then checked (residual W l) ls else none

theorem any_order (done : Finset (Fin n)) (e σ : Order n) (xs : List (Fin n)) (nd : xs.Nodup)
    (fresh : ∀i∈xs,i∉done) :
    checked (stage done e σ) (xs.map lock)=some (stage (done∪xs.toFinset) e σ) := by
  induction xs generalizing done with
  | nil=>simp [checked]
  | cons i js ih=>
    have notyet := fresh i (List.mem_cons_self ..)
    have tail : ∀j∈js,j∉insert i done := by
      intro j hj mem
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact (List.nodup_cons.mp nd).1 hj
      · exact fresh j (List.mem_cons_of_mem i hj) old
    rw [List.map_cons,checked,if_pos (exact_lock done e σ i notyet),step,ih _ (List.nodup_cons.mp nd).2 tail]
    congr 2;ext;simp [or_left_comm,or_assoc,or_comm]

def core (e σ : Order n) : Wiring (Fin n) := (List.finRange n).map (fun i=>⟨i,e i,σ i⟩)

theorem last_stage (e σ : Order n) : stage Finset.univ e σ=(core e σ).map (move data) := by
  have h (j : Fin n) : rows Finset.univ e σ j=[move data ⟨j,e j,σ j⟩] := by simp [rows,main,target,move]
  unfold stage core
  rw [show rows Finset.univ e σ=(fun j=>[move data ⟨j,e j,σ j⟩]) from funext h]
  rw [List.map_map]
  exact List.flatMap_pure_eq_map _ _

theorem initial_formula (e σ : Order n) : WiringResidue.formula (stage ∅ e σ)=SharingCircle.formula e σ := by
  unfold WiringResidue.formula stage SharingCircle.formula
  rw [List.flatMap_assoc]
  apply congrArg ((List.finRange n).flatMap ·)
  funext i
  simp only [rows,main,target,Finset.not_mem_empty,if_false,lock,Link.row]
  rfl

theorem all_steps (e σ : Order n) :
    checked (stage ∅ e σ) ((List.finRange n).map lock)=some ((core e σ).map (move data)) := by
  have all : (List.finRange n).toFinset=Finset.univ := by ext; simp
  simpa only [all,Finset.empty_union,last_stage] using any_order ∅ e σ (List.finRange n)
    (List.nodup_finRange n) (fun _ _=>Finset.not_mem_empty _)

theorem core_eval (e σ : Order n) (x : Fin n→Bool) :
    (WiringResidue.formula (core e σ)).eval x=true ↔ SharingCircle.Reduced e σ x := by
  simp only [WiringResidue.checks,core,List.mem_map,List.mem_finRange,true_and,
    forall_exists_index,forall_apply_eq_imp_iff₂]
  constructor
  · intro pass i;exact pass _ i rfl
  · rintro pass _ i rfl;exact pass i

theorem core_word (e σ : Order n) : HistoryCNF.BinarySAT (SharingCircle.word e σ) ↔
    ∃x,(WiringResidue.formula (core e σ)).eval x=true := by
  simp only [SharingCircle.word_iff,core_eval]

end PhysicalPnp.WiringPrivatePair.Circle
