import PhysicalPnp.ClauseLinearProbe
import Mathlib.Combinatorics.Hall.Finite

/-! A transversal for the free sites in the clauses touched by two pins.
A proper triple meeting the pair contributes exactly two ordered incidences
(free site, pinned site). Distinct clauses cannot share such an ordered
incidence. Counting them gives Hall's condition, including retained units. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open Std.Sat (CNF)
open ClauseLinearProbe (names Linear Proper OverlapOne overlap_symmetric)
variable [DecidableEq α]

def support (c : CNF.Clause α) : Finset α := (names c).toFinset

def freeSites (P : Finset α) (c : CNF.Clause α) := support c \ P

def touched (F : CNF α) (P : Finset α) :=
  F.toFinset.filter (fun c=>(support c ∩ P).Nonempty)

@[simp] theorem mem_touched (F : CNF α) (P : Finset α) (c : CNF.Clause α) :
    c∈touched F P ↔ c∈F ∧ (support c ∩ P).Nonempty := by simp [touched]

private def ports (P : Finset α) (c : CNF.Clause α) := freeSites P c ×ˢ (support c ∩ P)

private theorem two_ports (P : Finset α) (two : P.card=2) (c : CNF.Clause α)
    (proper : (names c).Nodup ∧ c.length=3) (touch : (support c ∩ P).Nonempty) :
    (ports P c).card=2 := by
  have three : (support c).card=3 := by
    rw [support,List.toFinset_card_of_nodup proper.1]
    simpa [names] using proper.2
  have used := Finset.card_pos.mpr touch
  have limit : (support c ∩ P).card≤2 := (Finset.card_le_card Finset.inter_subset_right).trans two.le
  have split := Finset.card_sdiff_add_card_inter (support c) P
  rw [ports,Finset.card_product,freeSites]
  rcases (show (support c ∩ P).card=1 ∨ (support c ∩ P).card=2 by omega) with h|h
  · rw [h,Nat.mul_one]; omega
  · rw [h]; omega

private theorem separate (P : Finset α) {c d : CNF.Clause α} (overlap : OverlapOne c d) :
    Disjoint (ports P c) (ports P d) := by
  apply Finset.disjoint_left.mpr
  intro z zc zd
  obtain ⟨fc,pc⟩ := Finset.mem_product.mp zc
  obtain ⟨fd,pd⟩ := Finset.mem_product.mp zd
  obtain ⟨uc,notPin⟩ := Finset.mem_sdiff.mp fc
  obtain ⟨ud,_⟩ := Finset.mem_sdiff.mp fd
  obtain ⟨vc,isPin⟩ := Finset.mem_inter.mp pc
  obtain ⟨vd,_⟩ := Finset.mem_inter.mp pd
  have eq := overlap z.2 (List.mem_toFinset.mp vc) (List.mem_toFinset.mp vd)
    z.1 (List.mem_toFinset.mp uc) (List.mem_toFinset.mp ud)
  exact notPin (eq ▸ isPin)

/-- All clauses meeting the two pins have distinct representatives outside the pins. -/
theorem representatives (F : CNF α) (proper : Proper F) (linear : Linear F)
    (P : Finset α) (two : P.card=2) :
    ∃ pick : ↥(touched F P)→α, Function.Injective pick ∧ ∀c,pick c∈freeSites P c.val := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun c : ↥(touched F P)=>freeSites P c.val)).mp
  intro S
  let slots (c : ↥(touched F P)) := ports P c.val
  let available := S.biUnion (fun c=>freeSites P c.val)
  have distinct : S.toSet.PairwiseDisjoint slots := by
    intro c _ d _ diff
    have mc := ((mem_touched F P c.val).mp c.property).1
    have md := ((mem_touched F P d.val).mp d.property).1
    exact separate P (List.Pairwise.forall overlap_symmetric linear mc md (fun eq=>diff (Subtype.ext eq)))
  have total : (S.biUnion slots).card=S.card*2 := by
    rw [Finset.card_biUnion distinct]
    calc
      _ = ∑ _c∈S,(2:ℕ) := Finset.sum_congr rfl (fun c _=>by
        obtain ⟨member,hit⟩ := (mem_touched F P c.val).mp c.property
        exact two_ports P two c.val (proper c.val member) hit)
      _ = _ := by simp
  have bound : S.biUnion slots ⊆ available ×ˢ P := by
    intro pair mem
    obtain ⟨c,hc,hpair⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨outside,inside⟩ := Finset.mem_product.mp hpair
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨c,hc,outside⟩,(Finset.mem_inter.mp inside).2⟩
  have limited := Finset.card_le_card bound
  rw [total,Finset.card_product,two] at limited
  change S.card≤available.card
  omega

end PhysicalPnp.ClauseLinearTwoProbe
