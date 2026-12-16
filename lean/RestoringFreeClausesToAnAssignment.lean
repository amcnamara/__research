import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

namespace FreeClauses

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A partial assignment. For a clause each entry names the value making
that literal true. Names outside its support have entry none. -/
abbrev Pattern (V : Type*) := V → Option Bool

def sites (c : Pattern V) : Finset V := univ.filter fun i => c i ≠ none

def matchesAll (t c : Pattern V) := ∀ i, c i ≠ none → t i = c i
def untouched (s c : Pattern V) := ∀ i, c i ≠ none → s i = none

def fill (s c : Pattern V) : Pattern V := fun i =>
  if c i = none then s i else c i

def clear (t c : Pattern V) : Pattern V := fun i =>
  if c i = none then t i else none

noncomputable def safe (U : Finset (Pattern V)) (s : Pattern V) :=
  U.filter fun c => ∃ i, c i ≠ none ∧ s i = c i

omit [Fintype V] in
theorem restored {s c : Pattern V} (h : untouched s c) :
    matchesAll (fill s c) c ∧ clear (fill s c) c = s := by
  constructor
  · intro i hi
    simp [fill, hi]
  · funext i
    by_cases hi : c i = none
    · simp [clear, fill, hi]
    · simp [clear, fill, hi, h i hi]

/-- A different fully true clause of the same width still has a true
literal after clearing this clause. -/
theorem other_safe {t a b : Pattern V} {U : Finset (Pattern V)}
    (hb : b ∈ U) (ha' : matchesAll t a) (hb' : matchesAll t b)
    (size : (sites a).card = (sites b).card) (diff : b ≠ a) :
    b ∈ safe U (clear t a) := by
  refine mem_filter.mpr ⟨hb, ?_⟩
  by_contra h
  have sub : sites b ⊆ sites a := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    intro ha
    exact h ⟨i, hn, by simp [clear, ha, hb' i hn]⟩
  have eq := eq_of_subset_of_card_le sub size.le
  apply diff
  funext i
  have same : b i ≠ none ↔ a i ≠ none := by
    simpa only [sites, mem_filter, mem_univ, true_and] using
      show i ∈ sites b ↔ i ∈ sites a from eq ▸ Iff.rfl
  by_cases hi : b i ≠ none
  · exact (hb' i hi).symm.trans (ha' i (same.mp hi))
  · have hi' : ¬ a i ≠ none := fun hn => hi (same.mpr hn)
    simp only [ne_eq, not_not] at hi hi'
    exact hi.trans hi'.symm

/-- The implication used from submodularity of column union rank. -/
def Marginal (R : Finset (Pattern V) → ℕ) :=
  ∀ s t, s ⊆ t → ∀ c, R t < R (insert c t) → R s < R (insert c s)

theorem charge {R : Finset (Pattern V) → ℕ} (hr : Marginal R)
    (U : Finset (Pattern V)) (t : Pattern V) (S : Finset (Pattern V)) (w : ℕ)
    (info : ∀ c ∈ S, c ∈ U ∧ (sites c).card = w ∧ matchesAll t c ∧
      R (safe U (clear t c)) < R (insert c (safe U (clear t c)))) :
    S.card ≤ R S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have rest := fun b (hb : b ∈ S) => info b (mem_insert_of_mem hb)
    obtain ⟨_, hw, ht, hj⟩ := info a (mem_insert_self _ _)
    have sub : S ⊆ safe U (clear t a) := by
      intro b hb
      obtain ⟨hU, hw', ht', _⟩ := rest b hb
      exact other_safe hU ht ht' (hw.trans hw'.symm) (fun e => ha (e ▸ hb))
    rw [card_insert_of_not_mem ha]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih rest) (hr _ _ sub _ hj))

/-- Count all exceptional signed columns over a family of partial assignments.
At fixed restored assignment the original partial assignment can be recovered
from the clause alone. The cap is the full union rank, at most twice the
rank of the parity questions. -/
theorem count {R : Finset (Pattern V) → ℕ} (hr : Marginal R)
    (U T : Finset (Pattern V)) (F : Finset (Pattern V × Pattern V)) (w cap : ℕ)
    (bound : ∀ s, R s ≤ cap)
    (info : ∀ p ∈ F, p.2 ∈ U ∧ (sites p.2).card = w ∧ untouched p.1 p.2 ∧
      R (safe U p.1) < R (insert p.2 (safe U p.1)) ∧ fill p.1 p.2 ∈ T) :
    F.card ≤ T.card * cap := by
  classical
  let f := fun p : Pattern V × Pattern V => fill p.1 p.2
  have target : F.toSet.MapsTo f T := fun p hp => (info p hp).2.2.2.2
  rw [card_eq_sum_card_fiberwise target]
  calc
    _ ≤ ∑ _t ∈ T, cap := by
      apply Finset.sum_le_sum
      intro t _
      let D := F.filter fun p => f p = t
      have pre (p) (h : p ∈ D) :
          p.2 ∈ U ∧ (sites p.2).card = w ∧ matchesAll t p.2 ∧
          clear t p.2 = p.1 ∧ R (safe U p.1) < R (insert p.2 (safe U p.1)) := by
        obtain ⟨hp, eq⟩ := mem_filter.mp h
        obtain ⟨hu, hw, ht, hj, _⟩ := info p hp
        obtain ⟨hm, hc⟩ := restored ht
        rw [← eq]
        exact ⟨hu, hw, hm, hc, hj⟩
      have inj : D.toSet.InjOn Prod.snd := by
        intro p hp q hq eq
        refine Prod.ext ?_ eq
        rw [← (pre p hp).2.2.2.1, ← (pre q hq).2.2.2.1, eq]
      change D.card ≤ cap
      rw [← card_image_of_injOn inj]
      refine le_trans (charge hr U t _ w ?_) (bound _)
      intro c hc
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      obtain ⟨hu, hw, ht, he, hj⟩ := pre p hp
      exact ⟨hu, hw, ht, by rw [he]; exact hj⟩
    _ = _ := by simp

#print axioms other_safe
#print axioms charge
#print axioms count

end FreeClauses
