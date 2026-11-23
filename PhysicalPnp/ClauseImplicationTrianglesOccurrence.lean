import PhysicalPnp.ClauseImplicationTriangles
import PhysicalPnp.ClauseOccurrenceCycle
import PhysicalPnp.ClauseAffineFilterProbe

/-! Triangle equations recover the whole copy subspace of the occurrence
construction, including on source words that violate the ternary clauses.
Pinning one clone row exposes exactly the original variable identifications. -/
namespace PhysicalPnp.ClauseImplicationTriangles

open ClauseLocalAffine (Satisfies Block)
open ClauseOccurrenceCycle

private theorem row_mem (A : Source n m) (t : Tag m) : row A t∈formula A :=
  List.mem_ofFn.mpr ⟨tagIndex m t,by simp⟩

private theorem arc_triple (A : Source n m) (p : Occ m) :
    (origin A p,clone n p)∈arcs (formula A) ∧ (clone n p,relay n p)∈arcs (formula A) ∧
    (relay n p,origin A p)∈arcs (formula A) :=
  ⟨(mem_arcs ..).mpr (Or.inl (row_mem A (.inr (.inl p)))),
   (mem_arcs ..).mpr (Or.inl (row_mem A (.inr (.inr (.inl p))))),
   (mem_arcs ..).mpr (Or.inl (row_mem A (.inr (.inr (.inr p)))))⟩

theorem occurrence_links (A : Source n m) (p : Occ m) :
    (origin A p,clone n p)∈linked (formula A) ∧ (clone n p,relay n p)∈linked (formula A) ∧
    (relay n p,origin A p)∈linked (formula A) := by
  obtain ⟨a,b,c⟩ := arc_triple A p
  exact ⟨(linked_iff ..).mpr ⟨a,_,b,c⟩,(linked_iff ..).mpr ⟨b,_,c,a⟩,(linked_iff ..).mpr ⟨c,_,a,b⟩⟩

private theorem row_arc_equal (A : Source n m) (x : Bits n) (t : Tag m) (i j : Fin (sites n m))
    (read : arc (row A t)=some (i,j)) : lift A x i=lift A x j := by
  rcases t with u|p|p|p
  · have size : (row A (.inl u)).length=3 := by simp [row]
    rcases (arc_iff ..).mp read with eq|eq <;> simp [eq] at size
  all_goals
    simp only [row,implication,arc,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    simp [origin]

theorem occurrence_lift (A : Source n m) (x : Bits n) :
    Satisfies (equations (formula A)) (lift A x) := by
  apply (agrees_iff ..).mpr
  intro i j linkedPair
  obtain ⟨c,mem,detected⟩ := List.mem_filterMap.mp ((linked_iff ..).mp linkedPair).1
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp mem
  exact row_arc_equal A x ((tagIndex m).symm u) i j detected

/-- The detected equations suffice to reconstruct every occurrence and relay
from its original assignment. Source SAT is unnecessary for this identity. -/
theorem occurrence_iff (A : Source n m) (y : Bits (sites n m)) :
    Satisfies (equations (formula A)) y ↔ y=lift A (project n m y) := by
  constructor
  · intro ok
    have agree := (agrees_iff ..).mp ok
    funext j
    obtain ⟨v,rfl⟩ := (siteIndex n m).surjective j
    rcases v with i|p|p
    · exact (lift_data A (project n m y) i).symm
    · exact (agree _ _ (occurrence_links A p).1).symm.trans (lift_clone A (project n m y) p).symm
    · exact (agree _ _ (occurrence_links A p).2.2).trans (lift_relay A (project n m y) p).symm
  · intro eq
    rw [eq]
    exact occurrence_lift A _

theorem occurrence_eval (A : Source n m) (y : Bits (sites n m))
    (agree : Satisfies (equations (formula A)) y) :
    (formula A).eval y=(original A).eval (project n m y) := by
  have eq := (occurrence_iff A y).mp agree
  exact Bool.eq_iff_iff.mpr ((congrArg (fun v=>(formula A).eval v=true) eq).to_iff.trans (lift_accepts A _))

theorem occurrence_probe (A : Source n m) (B : Block (sites n m)) (v : Bits B.address.length) :
    ClauseAffineFilter.extendible (equations (formula A)) B v=true ↔
      ∃x : Bits n,B.localWord (lift A x)=v := by
  rw [ClauseAffineFilter.extendible_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨project n m y,congrArg B.localWord ((occurrence_iff A y).mp h).symm⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,occurrence_lift A x,rfl⟩

/-- Feasible settings of a three-port clone row agree exactly on slots
whose original names agreed, even when the original clause repeats a name. -/
theorem occurrence_ports (A : Source n m) (i : Fin m) (v : Fin 3→Bool) :
    (∃ y,Satisfies (equations (formula A)) y ∧ ∀j,y (clone n (i,j))=v j) ↔
      ∀j k,(A i j).1=(A i k).1 → v j=v k := by
  constructor
  · rintro ⟨y,feasible,pins⟩ j k eq
    have copy (j : Fin 3) : v j=project n m y (A i j).1 := by
      rw [←pins j]
      exact (congrFun ((occurrence_iff A y).mp feasible) _).trans (lift_clone ..)
    exact (copy j).trans ((congrArg (project n m y) eq).trans (copy k).symm)
  · intro consistent
    let x : Bits n := fun a=>decide (∃j : Fin 3,(A i j).1=a ∧ v j=true)
    refine ⟨lift A x,occurrence_lift A x,fun j=>?_⟩
    rw [lift_clone]
    apply Bool.eq_iff_iff.mpr
    change decide (∃k : Fin 3,(A i k).1=(A i j).1 ∧ v k=true)=true ↔ v j=true
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨k,eq,hit⟩=>(consistent k j eq).symm.trans hit,fun hit=>⟨j,rfl,hit⟩⟩

end PhysicalPnp.ClauseImplicationTriangles
