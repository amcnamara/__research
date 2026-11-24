import PhysicalPnp.ClauseBalancedPadShape
import PhysicalPnp.ClauseThermalPort

/-! Count the two literal polarities separately on the materialized output.
Every host sign occurs exactly as often as the unsigned old host degree.
Every new private name occurs once at each sign. -/
namespace PhysicalPnp.ClauseBalancedPad

open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree)
open ClauseSparseEliminate (weight occurrences rowCost charge renamed_occurrences degree_split)
open private occurrences_append away from PhysicalPnp.ClauseRegularPadDegree

private theorem local_host : ∀s b : Bool,occurrences (ClauseEvenPad.block s) 0 b=if s=b then 1 else 0 := by decide +kernel

private theorem local_aux : ∀(s b : Bool) (j : Fin 7),occurrences (ClauseEvenPad.block s) j.succ b=1 := by decide +kernel

private theorem mounted_host (p : Vector (Fin n×Bool) m) (k : Fin m) (i : Fin n) (b : Bool) :
    occurrences (mounted p k) (base n m i) b=weight (i,!b) (p.get k) := by
  have law (l : Fin n×Bool) : weight (i,!b) l=if l.1=i then (if (!l.2)=b then 1 else 0) else 0 := by
    rcases l with ⟨j,s⟩
    by_cases eq : j=i <;> cases b <;> cases s <;> simp [eq,weight]
  rw [law]
  by_cases eq : (p.get k).1=i
  · rw [if_pos eq,←eq,←mount_zero,mounted,renamed_occurrences,local_host]
  · rw [if_neg eq]
    apply away
    intro j
    induction j using Fin.cases
    · exact fun match_=>eq ((base n m).injective match_)
    · exact fun match_=>separate i k _ match_.symm

private theorem mounted_private (p : Vector (Fin n×Bool) m) (k l : Fin m) (j : Fin 7) (b : Bool) :
    occurrences (mounted p l) (aux n k j) b=if l=k then 1 else 0 := by
  by_cases eq : l=k
  · subst l
    rw [if_pos rfl,←mount_aux (p:=p),mounted,renamed_occurrences,local_aux]
  · rw [if_neg eq]
    apply away
    intro t
    induction t using Fin.cases
    · exact separate (p.get l).1 k j
    · exact fun h=>eq ((aux_eq ..).mp h).1

private theorem signed_sum (F : Formula n) (i : Fin n) (b : Bool) :
    (∑k : Fin (width F),weight (i,b) ((ports F).get k))=occurrences F i b := by
  have listForm (G : Formula n) : (G.flatten.map (weight (i,b))).sum=occurrences G i b := by
    induction G with
    | nil=>rfl
    | cons c G ih=>simp [occurrences,charge,rowCost] at ih ⊢; exact ih
  rw [←listForm F,←List.sum_ofFn]
  have share : (fun k=>weight (i,b) ((ports F).get k))=weight (i,b) ∘ F.flatten.get := funext (fun k=>congrArg _ (port_get F k))
  rw [share,←List.map_ofFn,List.ofFn_get]

private theorem copies (p : Vector (Fin n×Bool) m) (v : Fin (space n m)) (b : Bool) :
    occurrences ((List.finRange m).flatMap (mounted p)) v b=∑k,occurrences (mounted p k) v b := by
  have each (ks : List (Fin m)) : occurrences (ks.flatMap (mounted p)) v b=(ks.map (fun k=>occurrences (mounted p k) v b)).sum := by
    induction ks with
    | nil=>rfl
    | cons k ks ih=>simp [occurrences_append,ih]
  rw [each,←List.ofFn_eq_map,List.sum_ofFn]

theorem signed_data (F : Formula n) (i : Fin n) (b : Bool) :
    occurrences (formula F) (data F i) b=degree F i := by
  rw [formula,build,data,occurrences_append,renamed_occurrences,copies]
  simp only [mounted_host,signed_sum]
  rw [←degree_split]
  cases b <;> simp [Nat.add_comm]

theorem signed_private (F : Formula n) (k : Fin (width F)) (j : Fin 7) (b : Bool) :
    occurrences (formula F) (privateSite F k j) b=1 := by
  rw [formula,build,privateSite,occurrences_append,away _ _ _ _ (fun i=>separate i k j),Nat.zero_add,copies]
  change (∑ l,occurrences (mounted (ports F) l) (aux n k j) b)=_
  simp [mounted_private]

theorem balanced (F : Formula n) (v : Fin (sites F)) :
    occurrences (formula F) v false=occurrences (formula F) v true := by
  obtain ⟨p,rfl⟩ := (index n (width F)).surjective v
  rcases p with i|⟨k,j⟩
  · exact (signed_data F i false).trans (signed_data F i true).symm
  · exact (signed_private F k j false).trans (signed_private F k j true).symm

theorem neutral (F : Formula n) (p : ClauseLinearProbe.Proper F) (v : Fin (sites F)) :
    ClauseProductMean.mean (formula F) (ClauseThermalPort.pinned v false)=
      ClauseProductMean.mean (formula F) (ClauseThermalPort.pinned v true) :=
  (ClauseThermalPort.neutral_iff _ (proper F p) v).mpr (balanced F v).symm

end PhysicalPnp.ClauseBalancedPad
