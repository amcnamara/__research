import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-! Partition separately for each code and each seed of random free
positions. Identifying a code from a faulty mask saves the union cost. -/
namespace FrozenAccess
open Finset

variable {X C R L : Type} [DecidableEq X] [DecidableEq L]
    [Fintype X] [Fintype C] [Fintype R]

structure Trial (X C R L : Type) where
  valid : C → Finset X
  bad : R → C → Finset X
  cell : R → C → X → L
  pick : X → C
  errors : Finset X

variable (a : Trial X C R L) (k : ℕ)

def Small := ∀ r c x, (univ.filter (fun y => a.cell r c x = a.cell r c y)).card ≤ 2^k

def Rich := ∀ r c x, x ∈ a.valid c → x ∉ a.bad r c →
    ∃ y, a.cell r c y = a.cell r c x ∧ a.pick y = c ∧ y ∈ a.valid c

def Charged := ∀ y, y ∈ a.valid (a.pick y) → y ∈ a.errors

omit [DecidableEq L] in
def tested := univ.biUnion a.valid

omit [Fintype R] in
theorem perSeed (size : Small a k) (hit : Rich a) (real : Charged a) (r : R) :
    (tested a).card ≤ (∑ c, (a.bad r c).card) + a.errors.card * 2^k := by
  let near := fun y => univ.filter (fun x => a.cell r (a.pick y) y = a.cell r (a.pick y) x)
  have sub : tested a ⊆ univ.biUnion (a.bad r) ∪ a.errors.biUnion near := by
    intro x hx
    obtain ⟨c,_,v⟩ := mem_biUnion.mp hx
    by_cases b : x ∈ a.bad r c
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,mem_univ c,b⟩)
    obtain ⟨y,eq,chosen,ok⟩ := hit r c x v b
    rw [← chosen] at ok eq
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,real y ok,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  have bounded : (a.errors.biUnion near).card ≤ a.errors.card * 2^k := by
    apply card_biUnion_le_card_mul
    exact fun y _ => size r (a.pick y) y
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le bounded))

/-- Uniform seeds for the independent free-position flags. B bounds
the total over seeds of the bad masks for a single code. -/
theorem average (size : Small a k) (hit : Rich a) (real : Charged a) (B : ℕ)
    (switching : ∀ c, ∑ r, (a.bad r c).card ≤ B) :
    Fintype.card R * (tested a).card ≤ Fintype.card C * B +
      Fintype.card R * (a.errors.card * 2^k) := by
  have total := sum_le_sum (s := univ) (fun r _ => perSeed a k size hit real r)
  rw [sum_add_distrib, sum_comm] at total
  have bound := sum_le_sum (s := univ) (fun c _ => switching c)
  have all := total.trans (Nat.add_le_add_right bound _)
  simpa only [sum_const,card_univ] using all

end FrozenAccess

#print axioms FrozenAccess.perSeed
#print axioms FrozenAccess.average
