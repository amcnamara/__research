import SupportBudgetFanIn
import SupportBudgetPrices

/-!
A family of partial tables for testing both arrival deadlines. The depth
parameter in this file is k + 4. The two groups of essential coordinates
are disjoint, with one remaining bit z.
-/

namespace CompactFusion.Budget

open Finset
open scoped Classical

structure Layout (n k : ℕ) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  z : Fin n
  a : Fin n
  b : Fin n
  c : Fin n
  aX : a ∈ X
  bX : b ∈ X
  cY : c ∈ Y
  ab : a ≠ b
  separate : Disjoint X Y
  zx : z ∉ X
  zy : z ∉ Y
  m : X.card = 2 ^ (k + 3) + 1
  t : Y.card = 2 ^ (k + 2) + 1
  total : X.card + Y.card + 1 = n

namespace Layout

variable {n k : ℕ}

theorem make (k : ℕ) : ∃ n, Nonempty (Layout n k) := by
  let m := 2 ^ (k+3) + 1
  let t := 2 ^ (k+2) + 1
  let n := m + t + 1
  have u : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨X,_,mx⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin n)).card by rw [u]; exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ 1))
  have rest := card_sdiff_add_card_eq_card (subset_univ X)
  rw [u,mx] at rest
  obtain ⟨Y,sub,ty⟩ := exists_subset_card_eq
    (show t ≤ (univ \ X).card by unfold n at *; omega)
  have dis : Disjoint X Y := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (sub y)).2 x
  have full := card_sdiff_add_card_eq_card (subset_univ (X ∪ Y))
  rw [u,card_union_of_disjoint dis,mx,ty] at full
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ \ (X ∪ Y)).card by unfold n at *; omega)
  have out := (mem_sdiff.mp hz).2
  obtain ⟨a,xa⟩ := card_pos.mp (show 0 < X.card by rw [mx]; exact Nat.succ_pos _)
  obtain ⟨b,xb⟩ := card_pos.mp (show 0 < (X.erase a).card by
    rw [card_erase_of_mem xa,mx]
    simp [m])
  obtain ⟨ne,xb⟩ := mem_erase.mp xb
  obtain ⟨c,yc⟩ := card_pos.mp (show 0 < Y.card by rw [ty]; exact Nat.succ_pos _)
  exact ⟨n,⟨X,Y,z,a,b,c,xa,xb,yc,ne.symm,dis,
    fun h => out (mem_union_left _ h),fun h => out (mem_union_right _ h),
    mx,ty,by rw [mx,ty]⟩⟩

variable (L : Layout n k)

def rest := L.Y.erase L.c
def right := insert L.z ((L.X.erase L.a).erase L.b)

theorem rest_card : L.rest.card = 2^(k+2) := by
  rw [rest,card_erase_of_mem L.cY,L.t,Nat.add_sub_cancel]

theorem right_card : L.right.card = 2^(k+3) := by
  have nz : L.z ∉ (L.X.erase L.a).erase L.b :=
    fun h => L.zx (mem_of_mem_erase (mem_of_mem_erase h))
  have bp : L.b ∈ L.X.erase L.a := mem_erase.mpr ⟨L.ab.symm,L.bX⟩
  rw [right,card_insert_of_not_mem nz,card_erase_of_mem bp,card_erase_of_mem L.aX,L.m]
  have h : 0 < 2^(k+3) := Nat.pow_pos (by decide)
  omega

def pos (x : Word n) : Prop :=
  (∃ i ∈ L.X, x i = true) ∧ x L.z = false ∧ x L.c = false ∧ ∀ i ∈ L.rest, x i = true

def neg (x : Word n) : Prop := ∀ i ∈ L.X, x i = false

def wrong (x : Word n) : Prop :=
  L.pos x ∨ (∀ i ∈ L.Y, x i = true) ∨ x L.z = true

theorem apart (x) (h : L.pos x) : ¬ L.neg x := by
  obtain ⟨i,hi,t⟩ := h.1
  exact fun r => Bool.false_ne_true ((r i hi).symm.trans t)

theorem cover (x) : L.pos x → L.wrong x := Or.inl

def word (A : Finset (Fin n)) : Word n := fun j => decide (j ∈ A)

@[simp] theorem word_on (A : Finset (Fin n)) (j : Fin n) : word A j = true ↔ j ∈ A := by
  simp [word]

@[simp] theorem word_off (A : Finset (Fin n)) (j : Fin n) : word A j = false ↔ j ∉ A := by
  simp [word]

theorem plus (A : Finset (Fin n)) (j) :
    Net.Along j (word (insert j A)) (word A) := by
  intro l e
  simp [word,e]

theorem minus (A : Finset (Fin n)) (j) :
    Net.Along j (word A) (word (A.erase j)) := by
  intro l e
  simp [word,e]

theorem x_pos {i} (h : i ∈ L.X) : L.pos (word (insert i L.rest)) := by
  have a : L.c ∉ L.X := fun s => disjoint_left.mp L.separate s L.cY
  have u : L.z ≠ i := fun e => L.zx (e.symm ▸ h)
  have v : L.c ≠ i := fun e => a (e.symm ▸ h)
  refine ⟨⟨i,h,by simp⟩,?_,?_,fun j t => (word_on _ _).mpr (mem_insert_of_mem t)⟩
  · simp [u,rest,L.zy]
  · simp [v,rest]

theorem sub_negative {A : Finset (Fin n)} (s : A ⊆ L.Y) : L.neg (word A) := by
  intro i h
  exact (word_off _ i).mpr (fun v => disjoint_left.mp L.separate h (s v))

theorem y_wrong : L.neg (word L.Y) ∧ L.wrong (word L.Y) :=
  ⟨L.sub_negative (Finset.Subset.refl _),.inr (.inl (fun _ y => (word_on _ _).mpr y))⟩

theorem z_wrong : L.neg (word {L.z}) ∧ L.wrong (word {L.z}) := by
  refine ⟨?_,.inr (.inr (by simp))⟩
  intro i hi
  simp [show i ≠ L.z from fun h => L.zx (h ▸ hi)]

theorem notOn {i} (h : i ∈ L.Y) : L.neg (word (L.Y.erase i)) ∧
    ¬ L.wrong (word (L.Y.erase i)) := by
  have yn := L.sub_negative (erase_subset i _)
  refine ⟨yn,?_⟩
  rintro (p|q|z)
  · exact L.apart _ p yn
  · simpa using q i h
  · exact L.zy (mem_of_mem_erase ((word_on _ _).mp z))

theorem empty : L.neg (word ∅) ∧ ¬ L.wrong (word ∅) := by
  have yn := L.sub_negative (empty_subset _)
  refine ⟨yn,?_⟩
  rintro (p|q|z)
  · exact L.apart _ p yn
  · simpa using q L.c L.cY
  · simp at z

/-- All input bits are essential even on the promise. -/
theorem necessary (C : Net n) (g : C.I) (w : C.Shows L.pos L.neg L.wrong g) :
    n ≤ C.size + 1 := by
  have xi : L.X ⊆ C.inputs g := by
    intro i hi
    have p := L.x_pos hi
    obtain ⟨n0,t0⟩ := L.notOn L.cY
    exact C.touches (plus L.rest i) ((w _ (.inl p)).mpr (.inl p))
      (fun v => t0 ((w _ (.inr n0)).mp v))
  have yi : L.Y ⊆ C.inputs g := by
    intro i hi
    obtain ⟨ny,ty⟩ := L.y_wrong
    obtain ⟨n0,t0⟩ := L.notOn hi
    exact C.touches (minus L.Y i) ((w _ (.inr ny)).mpr ty)
      (fun v => t0 ((w _ (.inr n0)).mp v))
  obtain ⟨nz,tz⟩ := L.z_wrong
  obtain ⟨n0,t0⟩ := L.empty
  have zi : L.z ∈ C.inputs g := C.touches (plus ∅ L.z) ((w _ (.inr nz)).mpr tz)
    (fun v => t0 ((w _ (.inr n0)).mp v))
  have ne : L.z ∉ L.X ∪ L.Y := by simp [L.zx,L.zy]
  have e := (card_le_card (insert_subset zi (union_subset xi yi))).trans (C.inputs_size g)
  rwa [card_insert_of_not_mem ne,card_union_of_disjoint L.separate,L.total] at e

/-- The second estimate uses two negative controls of the original
classification, both true for the residual, differing on every y coordinate. -/
theorem both_late (C : Net n) (f q : C.I) (w : C.Joint L.pos L.neg L.wrong f q) :
    k + 4 ≤ C.G.depth f ∧ k + 4 ≤ C.G.depth q := by
  constructor
  · have xi : L.X ⊆ C.inputs f := by
      intro i hi
      have p := L.x_pos hi
      have n0 := (L.notOn L.cY).1
      exact C.touches (plus L.rest i) ((w _ (.inl p)).1.mpr p)
        (fun v => L.apart _ ((w _ (.inr n0)).1.mp v) n0)
    have m := (card_le_card xi).trans (C.inputs_depth f)
    rw [L.m] at m
    by_contra! s
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show C.G.depth f ≤ k + 3 from Nat.le_of_lt_succ s)
    exact Nat.not_succ_le_self _ (m.trans h)
  · have one {x : Word n} (p : L.neg x ∧ L.wrong x) : C.G.val q x :=
      (w x (.inr p.1)).2.mpr ⟨p.2,fun h => L.apart _ h p.1⟩
    have ys : L.Y ⊆ C.losses (word L.Y) (word {L.z}) q := by
      intro i hi
      have ne : i ≠ L.z := fun e => L.zy (e ▸ hi)
      obtain ⟨n0,t0⟩ := L.notOn hi
      exact mem_filter.mpr ⟨mem_univ _,by simp [word,hi,ne],_,minus L.Y i,
        fun v => t0 ((w _ (.inr n0)).2.mp v).1⟩
    have l := (Nat.mul_le_mul_left 2 (card_le_card ys)).trans
      (C.two_true _ _ q (one L.y_wrong) (one L.z_wrong))
    rw [L.t] at l
    by_contra! s
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show C.G.depth q ≤ k + 3 from Nat.le_of_lt_succ s)
    have bad := l.trans h
    rw [pow_succ _ (k+2)] at bad
    omega

#print axioms necessary
#print axioms both_late

end Layout
end CompactFusion.Budget
