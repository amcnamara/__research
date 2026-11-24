import PhysicalPnp.ClauseRegularPadShape
import PhysicalPnp.ClauseSparseEliminatePadding

/-! Exact signed counts at every physical site. Each of the two signs
occurs in different actual rows of the attached plane, including at a host
which was unused in the source. -/
namespace PhysicalPnp.ClauseRegularPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree)
open ClauseSparseEliminate (occurrences weight charge rowCost renamed_occurrences degree_split)

private theorem occurrences_append (F G : Formula n) (i : Fin n) (b : Bool) :
    occurrences (F++G) i b=occurrences F i b+occurrences G i b := by
  simp [occurrences,charge]

private theorem away (F : Formula n) (f : Fin n ↪ Fin d) (i : Fin d) (b : Bool) (separate : ∀r,f r≠i) :
    occurrences (F.relabel f) i b=0 := by
  have zero (l : Fin n×Bool) : weight (i,b) (f l.1,l.2)=0 := by
    simp [weight,separate l.1]
  simp [occurrences,charge,rowCost,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,zero]

theorem mounted_sign (i k : Fin n) (j : Fin 9) (b : Bool) :
    occurrences (mounted k) (mount i j) b=if k=i then 2 else 0 := by
  by_cases eq : k=i
  · subst k
    rw [if_pos rfl,mounted,renamed_occurrences,local_sign]
  · rw [if_neg eq]
    exact away _ _ _ _ (fun l h=>eq ((mount_eq ..).mp h).1)

theorem signed_site (F : Formula n) (i : Fin n) (j : Fin 9) (b : Bool) :
    occurrences (formula F) (mount i j) b=(if j=0 then occurrences F i b else 0)+2 := by
  have sum_ (xs : List (Fin n)) :
      occurrences (xs.flatMap mounted) (mount i j) b=(xs.map (fun k=>if k=i then 2 else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih => simp [occurrences_append,mounted_sign,ih]
  have total : occurrences ((List.finRange n).flatMap mounted) (mount i j) b=2 := by
    rw [sum_,←List.ofFn_eq_map,List.sum_ofFn]
    simp
  rw [formula,occurrences_append,total]
  congr 1
  by_cases zero : j=0
  · subst j
    exact (renamed_occurrences F (data n) i b).trans (if_pos rfl).symm
  · rw [if_neg zero]
    exact away _ _ _ _ (fun k h=>zero ((mount_eq ..).mp h).2.symm)

theorem each_sign (F : Formula n) (v : Fin (sites n)) (b : Bool) : 2≤occurrences (formula F) v b := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (index n).surjective v
  change 2≤occurrences (formula F) (mount i j) b
  rw [signed_site]
  omega

theorem degree_site (F : Formula n) (i : Fin n) (j : Fin 9) :
    degree (formula F) (mount i j)=(if j=0 then degree F i else 0)+4 := by
  rw [←degree_split,←degree_split F i,signed_site,signed_site]
  by_cases zero : j=0
  · simp only [if_pos zero]
    omega
  · simp [zero]

theorem degree_data (F : Formula n) (i : Fin n) : degree (formula F) (data n i)=degree F i+4 := by
  simpa only [if_true] using degree_site F i 0

theorem degree_private (F : Formula n) (i : Fin n) (j : Fin 8) : degree (formula F) (privateSite i j)=4 := by
  simpa only [privateSite,Fin.succ_ne_zero,if_false,Nat.zero_add] using degree_site F i j.succ

theorem even_degree (F : Formula n) (original : ∀i,Even (degree F i)) (v : Fin (sites n)) :
    Even (degree (formula F) v) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (index n).surjective v
  change Even (degree (formula F) (mount i j))
  rw [degree_site]
  by_cases h : j=0
  · rw [if_pos h]
    exact (original i).add (by decide : Even 4)
  · rw [if_neg h]
    decide

private theorem mounted_contains (F : Formula n) (i : Fin n) (j : Fin 12) :
    (row j).relabel (mount i)∈formula F := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange i,List.mem_map_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩ : row j ∈ block)⟩

/-- The two occurrences of a sign are present in distinct physical clauses,
even when an arbitrary original formula contains repeated literals. -/
theorem two_rows (F : Formula n) (v : Fin (sites n)) (b : Bool) :
    ∃c∈formula F,∃d∈formula F,c≠d ∧ (v,b)∈c ∧ (v,b)∈d := by
  have pair : ∀(j : Fin 9) (s : Bool),∃p q : Fin 12,
      row p≠row q ∧ (j,s)∈row p ∧ (j,s)∈row q := by decide +kernel
  obtain ⟨⟨i,j⟩,rfl⟩ := (index n).surjective v
  obtain ⟨p,q,ne,inP,inQ⟩ := pair j b
  have inj : Function.Injective (fun l : Fin 9×Bool=>(mount i l.1,l.2)) := by
    rintro ⟨a,s⟩ ⟨d,t⟩ h
    obtain ⟨same,bit⟩ := Prod.mk.inj h
    exact Prod.ext ((mount i).injective same) bit
  refine ⟨_,mounted_contains F i p,_,mounted_contains F i q,fun h=>ne (List.map_injective_iff.mpr inj h),?_,?_⟩
  · exact List.mem_map_of_mem (f:=fun l=>(mount i l.1,l.2)) inP
  · exact List.mem_map_of_mem (f:=fun l=>(mount i l.1,l.2)) inQ

set_option maxHeartbeats 2000000 in
/-- The neutral extension preserves satisfiability. Its two host values
have different numbers of satisfying private states. -/
theorem extensions : ∀b : Bool, (Finset.univ.filter (fun q : Fin 8→Bool=>block.eval (Fin.cases b q))).card=
    if b then 24 else 27 := by decide +kernel

end PhysicalPnp.ClauseRegularPad
