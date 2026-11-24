import PhysicalPnp.FixedSearchCutLimit
import PhysicalPnp.TourSwitchLaneDialogue
import Mathlib.Data.List.Forall2

/-! The information charge from embedding disjointness into static cuts of
one binary file. Each cut is counted once. The bound concerns the number of
independent disjointness bits these embeddings certify. A computation may
cross the same cut many times. -/
namespace PhysicalPnp.TourSwitchCutCeiling

open TourSwitchLaneDialogue (Mask apart diagonal_injective)
open scoped BigOperators

/-- The two halves depend separately on the two inputs. The predicate acts
on their literal concatenation, with no extra channel to the reader. -/
structure Split (test : Word → Prop) (bits leftWidth rightWidth : ℕ) where
  left : Mask bits → Mask leftWidth
  right : Mask bits → Mask rightWidth
  correct : ∀ x y, test (List.ofFn (left x) ++ List.ofFn (right y)) ↔ apart x y

private theorem apart_swap {x y : Mask b} (h : apart x y) : apart y x := by
  intro i hy
  cases hx : x i with
  | false => rfl
  | true => exact False.elim (by simpa [hy] using h i hx)

/-- Two different left payloads have a right input that distinguishes them. -/
theorem Split.left_injective (E : Split test b u v) : Function.Injective E.left := by
  classical
  let read (y : Mask b) (l : Mask u) := decide (test (List.ofFn l ++ List.ofFn (E.right y)))
  exact diagonal_injective (fun x _ => E.left x) read (fun _ => rfl)
    (fun x y => by simp only [read, decide_eq_true_eq, E.correct])

theorem Split.right_injective (E : Split test b u v) : Function.Injective E.right := by
  classical
  let read (x : Mask b) (r : Mask v) := decide (test (List.ofFn (E.left x) ++ List.ofFn r))
  apply diagonal_injective (fun y _ => E.right y) read (fun _ => rfl)
  intro x y
  simp only [read, decide_eq_true_eq, E.correct]
  exact ⟨apart_swap, apart_swap⟩

private theorem width_le {b w : ℕ} (f : Mask b → Mask w) (inj : Function.Injective f) : b ≤ w := by
  have h := Fintype.card_le_of_injective f inj
  simpa only [Mask, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using h

theorem cut_bound (j : Fin (L+1)) (E : Split test b j.val (L-j.val)) :
    b ≤ min j.val (L-j.val) :=
  le_min (width_le E.left E.left_injective) (width_le E.right E.right_injective)

private def pack (w : Word) (h : w.length = k) : Mask k := fun i => w.get (i.cast h.symm)

private theorem ofFn_pack (w : Word) (h : w.length = k) : List.ofFn (pack w h) = w := by
  subst k
  exact List.ofFn_get w

/-- A fixed-length raw generator yields a split whenever its prefix is
independent of the right input and its suffix independent of the left input. -/
def Split.ofFile (j : Fin (L+1)) (file : Mask b → Mask b → Word) (test : Word → Prop)
    (length : ∀ x y, (file x y).length = L)
    (leftLocal : ∀ x y z, (file x y).take j.val = (file x z).take j.val)
    (rightLocal : ∀ x z y, (file x y).drop j.val = (file z y).drop j.val)
    (correct : ∀ x y, test (file x y) ↔ apart x y) : Split test b j.val (L-j.val) := by
  let zero : Mask b := fun _ => false
  have leftLen (x : Mask b) : ((file x zero).take j.val).length = j.val := by
    simp [length, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
  have rightLen (y : Mask b) : ((file zero y).drop j.val).length = L-j.val := by simp [length]
  refine ⟨fun x => pack _ (leftLen x), fun y => pack _ (rightLen y), ?_⟩
  intro x y
  rw [ofFn_pack, ofFn_pack, ←leftLocal x y zero, ←rightLocal x zero y,
    List.take_append_drop, correct]

theorem sum_cut_bound (cuts : Finset (Fin (L+1))) (bits : Fin (L+1) → ℕ)
    (test : Fin (L+1) → Word → Prop)
    (embed : ∀ j ∈ cuts, Nonempty (Split (test j) (bits j) j.val (L-j.val))) :
    ∑ j ∈ cuts, bits j ≤ ∑ j ∈ cuts, min j.val (L-j.val) :=
  Finset.sum_le_sum (fun j hj => (embed j hj).elim (cut_bound j))

theorem all_positions (L : ℕ) :
    (∑ j : Fin (L+1), min j.val (L-j.val)) = (L/2)*((L+1)/2) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => min j (L-j))]
  exact FixedSearch.CutLimit.capacity_exact L

/-- The embedding, its width, and even the predicate may vary by cut. -/
theorem sum_bound (cuts : Finset (Fin (L+1))) (bits : Fin (L+1) → ℕ)
    (test : Fin (L+1) → Word → Prop)
    (embed : ∀ j ∈ cuts, Nonempty (Split (test j) (bits j) j.val (L-j.val))) :
    ∑ j ∈ cuts, bits j ≤ (L/2)*((L+1)/2) := by
  calc
    _ ≤ ∑ j ∈ cuts, min j.val (L-j.val) := sum_cut_bound cuts bits test embed
    _ ≤ ∑ j : Fin (L+1), min j.val (L-j.val) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := all_positions L

/-- Applying the charge once per selected position in a single row-major
`v × v` adjacency file allows a different embedding at every position. -/
theorem raw_tour (v : ℕ) (cuts : Finset (Fin (v*v+1))) (bits : Fin (v*v+1) → ℕ)
    (embed : ∀ j ∈ cuts, Nonempty (Split
      (fun w => TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix v w))
      (bits j) j.val (v*v-j.val))) :
    ∑ j ∈ cuts, bits j ≤ (v*v/2)*((v*v+1)/2) :=
  sum_bound cuts bits _ embed

/-- One fixed executable raw predicate witnesses geometric sharpness. It
accepts precisely when no two reflected positions both carry a true bit. -/
def mirror (w : Word) : Bool :=
  decide (List.Forall₂ (fun a b : Bool => a = true → b = false) w w.reverse)

private theorem list_apart (x y : Mask b) :
    List.Forall₂ (fun a b : Bool => a = true → b = false) (List.ofFn x) (List.ofFn y) ↔
      apart x y := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨_, h⟩ i
    simpa using h i.val (by simp) (by simp)
  · intro h
    refine ⟨by simp, fun i hi _ => ?_⟩
    simpa using h ⟨i, by simpa using hi⟩

private theorem mirror_spelling (x y : Mask b) (padding : ℕ) :
    mirror (List.ofFn x ++ (List.replicate padding false ++ (List.ofFn y).reverse)) = true ↔
      apart x y := by
  simp only [mirror, decide_eq_true_eq, List.reverse_append, List.reverse_reverse,
    List.reverse_replicate, List.append_assoc]
  constructor
  · intro h
    have head (a : Mask b) (tail : Word) : (List.ofFn a ++ tail).take b = List.ofFn a := by
      simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn a) (l₂ := tail))
    exact (list_apart x y).mp (by simpa only [head] using List.forall₂_take b h)
  · intro h
    have zeros : List.Forall₂ (fun a b : Bool => a = true → b = false)
        (List.replicate padding false) (List.replicate padding false) := by
      apply List.forall₂_same.2
      intro bit mem
      simp [(List.mem_replicate.mp mem).2]
    exact List.rel_append ((list_apart x y).2 h)
      (List.rel_append zeros (List.rel_reverse ((list_apart y x).2 (apart_swap h))))

/-- Place the left payload at the front, the reversed right payload at the
back, and fill the unused middle positions with zeros. -/
def mirror_split (u v b : ℕ) (left : b ≤ u) (right : b ≤ v) :
    Split (fun w => mirror w = true) b u v where
  left x := pack (List.ofFn x ++ List.replicate (u-b) false) (by simp; omega)
  right y := pack (List.replicate (v-b) false ++ (List.ofFn y).reverse) (by simp; omega)
  correct x y := by
    simp only [ofFn_pack]
    simpa only [List.replicate_add, List.append_assoc] using mirror_spelling x y ((u-b)+(v-b))

/-- The same predicate and file length attain the full information ceiling
simultaneously, with the independently encoded words allowed to vary by cut. -/
theorem attained (L : ℕ) : ∃ bits : Fin (L+1) → ℕ,
    (∀ j, Nonempty (Split (fun w => mirror w = true) (bits j) j.val (L-j.val))) ∧
    (∑ j, bits j) = (L/2)*((L+1)/2) :=
  ⟨fun j => min j.val (L-j.val),
   fun _ => ⟨mirror_split _ _ _ (min_le_left _ _) (min_le_right _ _)⟩, all_positions L⟩

end PhysicalPnp.TourSwitchCutCeiling
