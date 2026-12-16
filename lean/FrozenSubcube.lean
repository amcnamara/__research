import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Changing unquoted physical inputs to select an actual signed exclusion. -/
namespace FrozenSubcube
open Finset

abbrev Mask (I : Type) := I → Bool

variable {I C J : Type} [DecidableEq I] [Fintype I]

def same (U : Finset I) (x y : Mask I) := ∀ i, i ∉ U → x i = y i

structure Table (I C J : Type) [DecidableEq I] [Fintype I] where
  pick : Mask I → C
  free : C → Finset I
  valid : C → Finset (Mask I)
  shape : ∀ c x y, x ∈ valid c → (y ∈ valid c ↔ same (free c) x y)
  response : C → J → Bool
  d : Mask I → J → Bool
  truth : Mask I → J → Bool
  lower : Mask I → Bool
  lowerTruth : Mask I → Bool
  sound : ∀ c x, x ∈ valid c → d x ≠ response c
  defect : ∀ x, x ∈ valid (pick x) → lowerTruth x = false
  program : ∀ x, lower x = false → truth x = response (pick x)

variable (a : Table I C J) {k : ℕ}

def Hits (k : ℕ) := ∀ (x : Mask I) (U : Finset I) (c : C), U.card = k →
    ∃ y, same U x y ∧ a.pick y = c

def Wrong (x : Mask I) := a.lower x ≠ a.lowerTruth x ∨ ∃ j, a.d x j ≠ a.truth x j

theorem force (h : Hits a k) (x : Mask I) (c : C) (v : x ∈ a.valid c)
    (U : Finset I) (sub : U ⊆ a.free c) (size : U.card = k) :
    ∃ y, same U x y ∧ a.pick y = c ∧ Wrong a y := by
  obtain ⟨y, eq, selected⟩ := h x U c size
  have good : y ∈ a.valid c := (a.shape c x y v).mpr
    (fun i hi => eq i (fun hu => hi (sub hu)))
  refine ⟨y, eq, selected, ?_⟩
  have mismatch := a.sound c y good
  rw [← selected] at good mismatch
  by_cases bad : a.lower y ≠ a.lowerTruth y
  · exact Or.inl bad
  have accepted := a.program y ((not_ne_iff.mp bad).trans (a.defect y good))
  right
  by_contra no
  apply mismatch
  rw [← accepted]
  exact funext (fun j => by_contra fun diff => no ⟨j,diff⟩)

omit [Fintype I] in
theorem sizeOfFace (S : Finset (Mask I)) (U : Finset I) (cap : U.card ≤ k)
    (common : ∀ x ∈ S, ∀ y ∈ S, same U x y) : S.card ≤ 2^k := by
  let f : Mask I → (U → Bool) := fun x i => x i
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy eq
    funext i
    by_cases hu : i ∈ U
    · exact congrFun eq ⟨i,hu⟩
    exact common x hx y hy i hu
  have bound := card_le_card_of_injOn f (fun x _ => mem_univ (f x)) inj
  have bound' : S.card ≤ 2^U.card := by
    simpa only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using bound
  exact bound'.trans (Nat.pow_le_pow_right (by decide) cap)

/-- One short cube per description plus a neighborhood per actually faulty
mask. A faulty mask identifies the responsible description via its selector. -/
theorem count [Fintype C] (h : Hits a k) (tested errors : Finset (Mask I))
    (claims : ∀ x ∈ tested, ∃ c, x ∈ a.valid c)
    (complete : ∀ y, Wrong a y → y ∈ errors) :
    tested.card ≤ (Fintype.card C + errors.card)*2^k := by
  classical
  choose U sub size using fun c : C =>
    exists_subset_card_eq (s := a.free c) (min_le_right k (a.free c).card)
  let short := fun c => if (a.free c).card ≤ k then a.valid c else ∅
  let near := fun y => univ.filter (same (U (a.pick y)) y)
  have covering : tested ⊆ univ.biUnion short ∪ errors.biUnion near := by
    intro x hx
    obtain ⟨c,good⟩ := claims x hx
    by_cases small : (a.free c).card ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,mem_univ c, by simpa [short,small] using good⟩)
    have uk := (size c).trans (min_eq_left (le_of_not_ge small))
    obtain ⟨y,eq,pick,bad⟩ := force a h x c good (U c) (sub c) uk
    refine mem_union_right _ (mem_biUnion.mpr ⟨y,complete y bad,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
    rw [pick]
    exact fun i hi => (eq i hi).symm
  have first : (univ.biUnion short).card ≤ (univ : Finset C).card * 2^k := by
    apply card_biUnion_le_card_mul
    intro c _
    by_cases small : (a.free c).card ≤ k
    · simpa only [short,if_pos small] using (sizeOfFace (a.valid c) (a.free c) small
        (fun x hx y hy => (a.shape c x y hx).mp hy))
    simp [short,small]
  have second : (errors.biUnion near).card ≤ errors.card * 2^k := by
    apply card_biUnion_le_card_mul
    intro y _
    refine sizeOfFace _ (U (a.pick y)) ((size _).le.trans (min_le_left _ _)) ?_
    intro x hx z hz i hi
    exact ((mem_filter.mp hx).2 i hi).symm.trans ((mem_filter.mp hz).2 i hi)
  rw [Nat.add_mul,← card_univ]
  exact (card_le_card covering).trans
    ((card_union_le _ _).trans (Nat.add_le_add first second))

end FrozenSubcube

#print axioms FrozenSubcube.force
#print axioms FrozenSubcube.count
