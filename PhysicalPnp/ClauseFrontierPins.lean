import PhysicalPnp.ClauseFrontierCubes
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A common exterior assignment can satisfy many wide clauses at once.
Width counts distinct names outside the free set; polarity and repeated
literals are unrestricted. -/
namespace PhysicalPnp.ClauseFrontierPins

open Std.Sat (CNF)
open ClauseFrontier (cube cube_card mem_cube)

variable {α : Type*} [Fintype α] [DecidableEq α]

def outside (c : CNF.Clause α) (p : Finset α) : Finset α := (c.map Prod.fst).toFinset \ p

def Hits (c : CNF.Clause α) (p : Finset α) (a : α→Bool) : Prop :=
  ∃l∈c,l.1∉p ∧ a l.1=l.2

instance (c : CNF.Clause α) (p : Finset α) (a : α→Bool) : Decidable (Hits c p a) :=
  inferInstanceAs (Decidable (∃l∈c,l.1∉p ∧ a l.1=l.2))

def misses (c : CNF.Clause α) (p : Finset α) : Finset (α→Bool) :=
  Finset.univ.filter fun a=>¬Hits c p a

theorem misses_le (c : CNF.Clause α) (p : Finset α) (D : ℕ) (wide : D≤(outside c p).card) :
    (misses c p).card≤2^(Fintype.card α-D) := by
  obtain ⟨s,sub,hs⟩:=Finset.exists_subset_card_eq wide
  let forbidden (i : α) := decide ((i,true)∉c)
  have contain : misses c p⊆cube sᶜ forbidden := by
    intro a h
    have no : ¬Hits c p a := (Finset.mem_filter.mp h).2
    apply (mem_cube ..).2
    intro i fixed
    have inside : i∈s := by simpa using fixed
    obtain ⟨present,ext⟩:=Finset.mem_sdiff.mp (sub inside)
    obtain ⟨⟨j,b⟩,hl,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp present)
    change j=i at eq
    subst j
    by_cases pos:(i,true)∈c
    · have off : a i≠true := fun eq=>no ⟨_,pos,ext,eq⟩
      simpa [forbidden,pos] using Bool.eq_false_iff.mpr off
    · have neg : (i,false)∈c := by cases b <;> simp_all
      have on : a i≠false := fun eq=>no ⟨_,neg,ext,eq⟩
      simpa [forbidden,pos] using Bool.eq_true_of_not_eq_false on
  exact (Finset.card_le_card contain).trans_eq (by rw [cube_card,Finset.card_compl,hs])

/-- Union bound on all assignments that fail to kill at least one listed row. -/
theorem bad_count (rows : List (CNF.Clause α)) (p : Finset α) (D : ℕ)
    (wide : ∀c∈rows,D≤(outside c p).card) :
    (Finset.univ.biUnion (fun i : Fin rows.length=>misses (rows.get i) p)).card≤
      rows.length*2^(Fintype.card α-D) := by
  simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin rows.length))
    (fun i=>misses (rows.get i) p) (2^(Fintype.card α-D))
    (fun i _=>misses_le _ _ _ (wide _ (List.get_mem ..)))

theorem exists_pinning (rows : List (CNF.Clause α)) (p : Finset α) (D : ℕ)
    (few : rows.length<2^D) (wide : ∀c∈rows,D≤(outside c p).card) :
    ∃base : α→Bool,∀c∈rows,∃l∈c,l.1∉p ∧ base l.1=l.2 := by
  classical
  by_cases empty : rows=[]
  · simp [empty]
  have dc : D≤Fintype.card α := (wide _ (List.head_mem empty)).trans (Finset.card_le_univ _)
  let bad := Finset.univ.biUnion (fun i : Fin rows.length=>misses (rows.get i) p)
  have bound : bad.card<(Finset.univ : Finset (α→Bool)).card := calc
    _ ≤ rows.length*2^(Fintype.card α-D) := bad_count rows p D wide
    _ < 2^D*2^(Fintype.card α-D) := Nat.mul_lt_mul_of_pos_right few (by positivity)
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le dc]; simp
  by_contra h
  have cover : Finset.univ⊆bad := by
    intro a _
    by_contra member
    apply h
    refine ⟨a,fun c m=>?_⟩
    by_contra skip
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp m
    exact member (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,skip⟩⟩)
  exact (not_le_of_gt bound) (Finset.card_le_card cover)

end PhysicalPnp.ClauseFrontierPins
