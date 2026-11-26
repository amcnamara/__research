import PhysicalPnp.SingleRailCoverMoves
import PhysicalPnp.WiringSoftGround
import Mathlib.Data.Finset.Card

/-! A single-station sweep between integral settings of a permutation ring.
Only a row with a changed input can become newly violated. Each station
belongs to at most three rows, independent of its assigned integer. -/
namespace PhysicalPnp.SingleRailCoverDefect
open SharingCircle (Order)
open SingleRailCoverMoves (Scaled)

def mixed (a b : Fin n→ℤ) (cut : ℕ) (i : Fin n) := if i.val<cut then b i else a i

theorem mixed_zero (a b : Fin n→ℤ) : mixed a b 0=a := by funext i;simp [mixed]

theorem mixed_end (a b : Fin n→ℤ) : mixed a b n=b := by funext i;simp [mixed,i.isLt]

def bad (e p : Order n) (q : ℤ) (x : Fin n→ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>x i+x (e i)+x (p i)≠q)

theorem bad_empty (e p : Order n) (q : ℤ) (x : Fin n→ℤ) (h : Scaled e p q x) :
    bad e p q x=∅ := by ext i;simp [bad,h i]

def changed [DecidableEq B] [Fintype I] (x y : I→B) : Finset I := Finset.univ.filter (fun i=>x i≠y i)

theorem mixed_step (a b : Fin n→ℤ) (t : ℕ) : hammingDist (mixed a b t) (mixed a b (t+1))≤1 := by
  have small (hn : t<n) : changed (mixed a b t) (mixed a b (t+1)) ⊆ {⟨t,hn⟩} := by
    intro i h
    have diff:=(Finset.mem_filter.mp h).2
    apply Finset.mem_singleton.mpr;apply Fin.ext
    by_contra different
    have e : i.val<t+1 ↔ i.val<t := by omega
    simp only [mixed,e] at diff
    exact diff rfl
  by_cases hn:t<n
  · exact (Finset.card_le_card (small hn)).trans (by simp)
  · have eq : mixed a b t=mixed a b (t+1) := by
      funext i;simp [mixed,show i.val<t by omega,show i.val<t+1 by omega]
    simp [eq]

/-- When both endpoints satisfy a row, a failure in the mixed state requires
both a changed port already swept and a changed port still to be swept. -/
theorem straddles (e p : Order n) (q : ℤ) (a b : Fin n→ℤ) (cut : ℕ) (i : Fin n)
    (left : a i+a (e i)+a (p i)=q) (right : b i+b (e i)+b (p i)=q)
    (h : i∈bad e p q (mixed a b cut)) :
    (∃j∈([i,e i,p i] : List (Fin n)),a j≠b j ∧ j.val<cut) ∧
    (∃j∈([i,e i,p i] : List (Fin n)),a j≠b j ∧ cut≤j.val) := by
  have fail:=(Finset.mem_filter.mp h).2
  constructor <;> by_contra! none
  · have restore (j : Fin n) (mem : j∈[i,e i,p i]) : mixed a b cut j=a j := by
      by_cases d:a j=b j
      · simp [mixed,d]
      · simp [mixed,not_lt.mpr (none j mem d)]
    exact fail (by simpa only [restore i (by simp),restore (e i) (by simp),restore (p i) (by simp)] using left)
  · have restore (j : Fin n) (mem : j∈[i,e i,p i]) : mixed a b cut j=b j := by
      by_cases d:a j=b j
      · simp [mixed,d]
      · simp [mixed,none j mem d]
    exact fail (by simpa only [restore i (by simp),restore (e i) (by simp),restore (p i) (by simp)] using right)

theorem perturb (e p : Order n) (q : ℤ) (x y : Fin n→ℤ) :
    (bad e p q y).card≤(bad e p q x).card+3*hammingDist x y := by
  let c:=changed x y
  have cover : bad e p q y⊆(bad e p q x∪c) ∪ (c.map e.symm.toEmbedding ∪ c.map p.symm.toEmbedding) := by
    intro i hi
    by_cases old:i∈bad e p q x
    · simp [old]
    by_cases a:x i=y i
    · by_cases b:x (e i)=y (e i)
      · have d:x (p i)≠y (p i) := by
          intro eq_
          apply old
          have fail:=(Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [a,b,eq_]⟩
        have into : i∈c.map p.symm.toEmbedding :=
          Finset.mem_map.mpr ⟨p i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,p.symm_apply_apply i⟩
        simp [into]
      · have into : i∈c.map e.symm.toEmbedding :=
          Finset.mem_map.mpr ⟨e i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,e.symm_apply_apply i⟩
        simp [into]
    · have into:i∈c:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
      simp [into]
  have c1:=Finset.card_le_card cover
  have c2:=Finset.card_union_le (bad e p q x ∪ c) (c.map e.symm.toEmbedding∪c.map p.symm.toEmbedding)
  have c3:=Finset.card_union_le (bad e p q x) c
  have c4:=Finset.card_union_le (c.map e.symm.toEmbedding) (c.map p.symm.toEmbedding)
  simp only [Finset.card_map] at c4
  change _≤_+3*c.card
  omega

theorem sweep_bad (e p : Order n) (q : ℤ) (a b : Fin n→ℤ) (cut : ℕ) :
    (bad e p q (mixed a b cut)).card≤(bad e p q a).card+3*hammingDist a b := by
  have subset_ : changed a (mixed a b cut)⊆changed a b := by
    intro i hi
    have h:=(Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by intro eq_;simp [mixed,eq_] at h⟩
  exact (perturb e p q a _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Finset.card_le_card subset_)) _)

end PhysicalPnp.SingleRailCoverDefect
