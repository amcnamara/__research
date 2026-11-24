import PhysicalPnp.ClauseMatchedPairsSyndrome

/-! Decode legal cell choices back to the original physical installation and
CNF assignment. Cell names travel with their records through permutations,
including when several records have the same columns. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseSyndrome (Choice Cell Signal reading outputs)
open scoped symmDiff
open private same_sum accumulate partialState from PhysicalPnp.ClauseMatchedPairsSyndromeCore
open private safe_iff from PhysicalPnp.ClauseMatchedPairsSyndrome

private theorem count_parity [DecidableEq V] (v : V) (xs : List V) :
    parity (fun w=>decide (w=v)) xs=decide (xs.count v%2=1) := by
  have flips (m : ℕ) : (!decide (m%2=1))=decide ((m+1)%2=1) := by
    apply Bool.eq_iff_iff.mpr; simp; omega
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change (decide (a=v) ^^ parity _ xs)=_
    rw [ih,List.count_cons]
    by_cases eq:a=v
    · subst a; simpa using flips (xs.count v)
    · simp [eq,Ne.symm eq]

/-- The physical incidence matrix counts a repeated variable modulo two. -/
theorem column_iff [DecidableEq V] (es : List (Equation V)) (v : V) (i : Fin es.length) :
    i∈column es v ↔ (es.get i).1.count v%2=1 := by
  simp [column,measure,count_parity]

def labels [DecidableEq G] : List G→List Choice→G→Choice
  | g::gs,k::ks=>Function.update (labels gs ks) g k
  | _,_=>fun _=>.off

private theorem reading_labels [DecidableEq G] (c : G→Cell r) (gs : List G) (ks : List Choice)
    (nd : gs.Nodup) (s : Signal r) (ok : reading (gs.map c) ks=some s) :
    combined (fun g=>(c g).read (labels gs ks g)) gs=s := by
  induction gs generalizing ks s with
  | nil=>cases ks <;> simp_all [reading,combined]
  | cons g gs ih=>
    cases ks with
    | nil=>simp [reading] at ok
    | cons k ks=>
      obtain ⟨u,rest,rfl⟩:=Option.map_eq_some_iff.mp ok
      have orig:=ih ks (List.nodup_cons.mp nd).2 u rest
      have same : combined (fun i=>(c i).read (labels (g::gs) (k::ks) i)) gs =
          combined (fun i=>(c i).read (labels gs ks i)) gs := by
        apply same_sum; intro i hi
        have ne : i≠g := fun e=>(List.nodup_cons.mp nd).1 (e ▸ hi)
        simp [labels,ne]
      rw [combined,same,orig]; simp [labels]

private theorem reading_map (c : G→Cell r) (gs : List G) (q : G→Choice) :
    reading (gs.map c) (gs.map q)=some (combined (fun g=>(c g).read (q g)) gs) := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>simp [reading,ih,combined]

def arrangedCells (F : Formula n) (gs : List (Group F)) := gs.map (fun g=>cell (compile F).equations (addresses F g))
def restoreSites (F : Formula n) (gs : List (Group F)) (ks : List Choice) := legalState F (labels gs ks)
def restore (F : Formula n) (gs : List (Group F)) (ks : List Choice) := project F (restoreSites F gs ks)

private theorem total (F : Formula n) (gs : List (Group F)) (perm_ : gs.Perm (groups F)) (q : Group F→Choice) :
    combined (fun g=>(cell (compile F).equations (addresses F g)).read (q g)) gs =
      measure (compile F).equations (legalState F q) := by
  have nd := perm_.nodup_iff.mpr (show (groups F).Nodup from List.nodup_dedup _)
  rw [accumulate _ (owner F) _ (at_owner F) _ gs nd]
  congr 1; funext v
  have mem := perm_.mem_iff.mpr (listed_group F (owner F v))
  simp [partialState,legalState,mem]

theorem restore_accepts (F : Formula n) (gs : List (Group F)) (perm_ : gs.Perm (groups F))
    (ks : List Choice) (ok : reading (arrangedCells F gs) ks=some (physicalTarget F)) :
    (compile F).check (restoreSites F gs ks)=true := by
  have nd := perm_.nodup_iff.mpr (show (groups F).Nodup from List.nodup_dedup _)
  have h:=reading_labels _ gs ks nd _ ok
  rw [total F gs perm_] at h
  exact (Board.check_iff ..).mpr ⟨(measured ..).mp h,legal_sensors F _⟩

theorem restore_sat (F : Formula n) (gs : List (Group F)) (perm_ : gs.Perm (groups F))
    (ks : List Choice) (ok : reading (arrangedCells F gs) ks=some (physicalTarget F)) :
    F.eval (restore F gs ks)=true :=
  (reconstruct F _ ((Board.check_iff ..).mp (restore_accepts F gs perm_ ks ok))).1

/-- A satisfying model provides a specific legal labeled tape in any public
order of the cells. This direction uses the canonical off choice for a free
bit whose value is false. -/
def choiceTape (F : Formula n) (gs : List (Group F)) (x : Fin n→Bool) :=
  gs.map (choose F (extend F x))

theorem choiceTape_read (F : Formula n) (gs : List (Group F)) (perm_ : gs.Perm (groups F))
    (x : Fin n→Bool) (sat : F.eval x=true) :
    reading (arrangedCells F gs) (choiceTape F gs x)=some (physicalTarget F) := by
  have accepts:=extend_accepts F x sat
  rw [arrangedCells,choiceTape,reading_map,total F gs perm_,encode_state F _ accepts.2]
  exact congrArg some ((measured ..).mpr accepts.1)

theorem arranged_target (F : Formula n) (gs : List (Group F)) (perm_ : gs.Perm (groups F)) :
    physicalTarget F∈outputs (arrangedCells F gs) ↔ ∃ x,F.eval x=true := by
  rw [ClauseSyndrome.reachable]
  exact ⟨fun ⟨ks,ok⟩=>⟨_,restore_sat F gs perm_ ks ok⟩,
    fun ⟨x,ok⟩=>⟨_,choiceTape_read F gs perm_ x ok⟩⟩

end PhysicalPnp.ClauseMatchedPairs.Syndrome
