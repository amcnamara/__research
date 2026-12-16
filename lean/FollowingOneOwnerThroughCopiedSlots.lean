import TwoPositivePathsThroughOneGate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
Every input slot in a string of copies has at most one most recent
start. Unassigned slots are allowed. The same account bounds the cost
of multiple paths from a controlling OR and of extra arms at an AND.
-/

namespace CompactFusion.CopySlots

open Finset Fintype
open scoped Classical

variable {I J T E : Type*} [Fintype I] [Fintype J] [Fintype T] [Fintype E]

noncomputable def owned (f : J → Option I) (i : I) :=
  (univ : Finset J).filter (fun j => f j = some i)

theorem supply (f : J → Option I) : ∑ i, (owned f i).card ≤ Fintype.card J := by
  have dis : (univ : Finset I).toSet.PairwiseDisjoint (owned f) := by
    intro i _ k _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    exact hne (Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [← card_biUnion dis]
  exact Finset.card_le_univ _

noncomputable def direct (slot : J → Option I) (out : E → Option I) :=
  (univ : Finset I).filter (fun i => (owned slot i).card = 1 ∧ (owned out i).card = 0)

/-- All but at most (#slots − #starts) + 2 #exits have one recipient
inside and none outside. We use the rearranged inequality even if there
are fewer slots than starts. -/
theorem single (slot : J → Option I) (out : E → Option I)
    (path : ∀ i, (∃ j, slot j = some i) ∨ (∃ e, out e = some i)) :
    2 * Fintype.card I ≤ (direct slot out).card + Fintype.card J + 2 * Fintype.card E := by
  let C := direct slot out
  have step (i : I) : 2 ≤ (if i ∈ C then 1 else 0) +
      (owned slot i).card + 2 * (owned out i).card := by
    have need : 0 < (owned slot i).card ∨ 0 < (owned out i).card := by
      rcases path i with ⟨j,h⟩ | ⟨j,h⟩
      · exact .inl (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      · exact .inr (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have hc : i ∈ C ↔ (owned slot i).card = 1 ∧ (owned out i).card = 0 := by
      simp [C, direct]
    simp only [hc]
    split <;> omega
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  have ones : ∑ i, (if i ∈ C then 1 else 0 : ℕ) = (direct slot out).card := by
    rw [← sum_filter]
    simp [C]
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, ones] at h
  have := supply slot
  have := supply out
  omega

theorem one_recipient {slot : J → Option I} {out : E → Option I}
    {i : I} (hi : i ∈ direct slot out) :
    (∃! j, slot j = some i) ∧ (∀ e, out e ≠ some i) := by
  obtain ⟨n,z⟩ := (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := card_eq_one.mp n
  have a (l : J) : slot l = some i ↔ l = j := by
    have : l ∈ owned slot i ↔ l = j := by rw [hj, mem_singleton]
    simpa [owned] using this
  have b := card_eq_zero.mp z
  exact ⟨⟨j, (a j).mpr rfl, fun l h => (a l).mp h⟩, fun e h =>
    (by
      have k : e ∈ owned out i := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [b] at k
      simp at k)⟩

/-- The number of starts requiring more than v disabled entrances, even
when an individual start has enormous fanout. -/
theorem expensive (bodies : T → Option I) (v : ℕ) :
    ((univ : Finset I).filter fun i => v < (owned bodies i).card).card * (v + 1) ≤
      Fintype.card T := by
  let L := (univ : Finset I).filter fun i => v < (owned bodies i).card
  have h : (∑ _ ∈ L, (v + 1)) ≤ ∑ i ∈ L, (owned bodies i).card :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const, smul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ L)
    (fun _ _ _ => Nat.zero_le _)).trans (supply bodies))

end CompactFusion.CopySlots

namespace CompactFusion.DAG

variable {I Z : Type*} (D : DAG I Z) (frozen : I → Prop)

open scoped Classical

/-- Stop at disabled gates. Their values on the whole domain remain
unchanged. We only require stability on the particular square of interest. -/
noncomputable def stopAt : DAG I Z where
  node g := if frozen g then .source else D.node g
  depth := D.depth
  val := D.val
  andGate := by
    intro g a b h
    split at h
    · cases h
    · exact D.andGate h
  orGate := by
    intro g a b h
    split at h
    · cases h
    · exact D.orGate h

variable {D frozen} {region S : I → Prop} {next out : I} {x y : Z}

theorem stableFrom (source : D.From S x y)
    (fixed : ∀ i, frozen i → D.val i x → D.val i y) :
    (D.stopAt frozen).From S x y := by
  intro i node on off
  change (if frozen i then Node.source else D.node i) = .source at node
  split at node
  · rename_i hf
    exact False.elim (off (fixed i hf on))
  · exact source i node on off

/-- All raw positives of both chosen labels and their initial gates are in
the region. Every crossing wire enters either the recipient or a gate
held fixed by a third permission. The shared target may have other inputs. -/
theorem barrier (first : ∀ i, S i → region i)
    (last : ¬ region out)
    (cross : ∀ i j, region i → D.Uses i j → region j ∨ j = next ∨ frozen j) :
    ¬ (D.stopAt frozen).Avoid S next out := by
  intro path
  apply last
  clear last
  induction path with
  | start hs _ => exact first _ hs
  | @step i j _ edge hn inside =>
    have hf : ¬ frozen j := by
      rintro f
      obtain ⟨k,w⟩ := edge
      simp [stopAt,f] at w
    have orig : D.Uses i j := by simpa [Uses,stopAt,hf] using edge
    rcases cross i j inside orig with h|h|h
    · exact h
    · exact False.elim (hn h)
    · exact False.elim (hf h)

/-- The decision on the interval is the original value at the recipient. -/
theorem preserved {lo hi z : Z}
    (first : ∀ i, S i → region i) (last : ¬ region out)
    (cross : ∀ i j, region i → D.Uses i j → region j ∨ j = next ∨ frozen j)
    (fixed : ∀ i, frozen i → D.val i lo ∧ D.val i z)
    (down : D.From S z lo) (up : D.From S hi z)
    (off : ¬ D.val out lo) (on : D.val out hi) : D.val next z ↔ D.val out z :=
  between (D := D.stopAt frozen) (z := z) (lo := lo) (hi := hi) (barrier first last cross)
    (stableFrom down fun i f _ => (fixed i f).1)
    (stableFrom up fun i f _ => (fixed i f).2) off on

end CompactFusion.DAG

#print axioms CompactFusion.CopySlots.single
#print axioms CompactFusion.CopySlots.one_recipient
#print axioms CompactFusion.CopySlots.expensive
#print axioms CompactFusion.DAG.preserved

namespace CompactFusion.CopySlots

open Finset Fintype
open scoped Classical

variable {I J E T : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype T]

/-- Direct instances give distinct targets, including after filtering out
large lists of bypasses. -/
theorem only_next (slot : I → Option I) (out : E → Option I) (body : T → Option I)
    (path : ∀ i, (∃ j, slot j = some i) ∨ (∃ e, out e = some i)) (v : ℕ) :
    ∃ A : Finset I,
      Fintype.card I ≤ A.card + 2 * Fintype.card E + Fintype.card T / (v + 1) ∧
      ∀ i ∈ A, (∃! j, slot j = some i) ∧ (∀ e, out e ≠ some i) ∧
        (owned body i).card ≤ v := by
  let bad := (univ : Finset I).filter (fun i => v < (owned body i).card)
  let H := direct slot out
  have c : bad.card ≤ Fintype.card T / (v + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos v)).mpr (expensive body v)
  refine ⟨H \ bad, ?_, ?_⟩
  · have h : 2 * Fintype.card I ≤ H.card + Fintype.card I + 2 * Fintype.card E :=
      single slot out path
    have bound : H.card ≤ (H \ bad).card + bad.card := by
      exact (card_le_card (show H ⊆ (H \ bad) ∪ bad from by
        intro i hi
        by_cases z : i ∈ bad
        · exact mem_union_right _ z
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,z⟩))).trans (card_union_le _ _)
    omega
  · intro i h
    obtain ⟨ih,nb⟩ := mem_sdiff.mp h
    obtain ⟨one,none⟩ := one_recipient ih
    exact ⟨one,none,le_of_not_gt (fun gt => nb (mem_filter.mpr ⟨mem_univ _,gt⟩))⟩

omit [Fintype I] in
/-- Lowering j when i is already disabled has a drop test with every
other label enabled, so the later start at j must be on. If the next start uses this OR, the negative arm that
restores the value must have the very same label as the first start. -/
theorem own_arm {K Z : Type*} {D : DAG K Z} {x : Z} {i h : I}
    {P T J L : K} {N : I → K}
    (gate : D.node T = .join P (N h))
    (later : D.node J = .meet L T)
    (closed : ¬ D.val P x) (needed : D.val J x)
    (off : ∀ k, k ≠ i → ¬ D.val (N k) x) : h = i := by
  have z := (((D.andGate later).2.2 x).mp needed).2
  have a := (((D.orGate gate).2.2 x).mp z).resolve_left closed
  exact by_contra fun hn => off h hn a

/-- No interval selection is needed. If the sole owned ORs must be paid
by the forced core, excess forced uses or a lost body slot, charge four
units per surplus gate. -/
theorem restore (slot : J → Option I) (out : E → Option I)
    (path : ∀ i, (∃ j, slot j = some i) ∨ (∃ e, out e = some i))
    (b d r excess singles e : ℕ)
    (outside : Fintype.card E ≤ 2 * b + 1)
    (core : r + Fintype.card J + b ≤ Fintype.card I + d)
    (forced : Fintype.card I + r + excess + singles ≤ 2 * r + Fintype.card J + e)
    (paid : (direct slot out).card ≤ r + 2 * excess + singles + e) :
    Fintype.card I ≤ 4 * d + 4 * e + 2 := by
  have := single slot out path
  omega

end CompactFusion.CopySlots

#print axioms CompactFusion.CopySlots.only_next
#print axioms CompactFusion.CopySlots.own_arm
#print axioms CompactFusion.CopySlots.restore
