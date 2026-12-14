import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AdaptiveFourier
open Finset

abbrev Word (I : Type) := I → Bool
abbrev History (I : Type) := List (I × Bool)
abbrev Record (I Y : Type) := History I × Finset Y

inductive Tree (I Y : Type) where
  | output (s : Finset Y)
  | sign (i : I) (no yes : Tree I Y)
  | equal (u : Y) (no yes : Tree I Y)

variable {I Y : Type} [DecidableEq I] [DecidableEq Y]

def width (c : History I) : ℕ := (c.map Prod.fst).toFinset.card

def fits (x : Word I) (c : History I) : Bool :=
  c.all fun z => x z.1 == z.2

noncomputable def mass [Fintype I] (c : History I) (w : Word I → ℝ) :=
  ∑ x, if fits x c then w x else 0

namespace Tree

def wins (t : Y) (x : Word I) : Tree I Y → Bool
  | .output s => decide (t ∈ s)
  | .sign i no yes => if x i then wins t x yes else wins t x no
  | .equal u no yes => if t = u then wins t x yes else wins t x no

def trace (x : Word I) : Tree I Y → History I
  | .output _ => []
  | .sign i no yes => (i,x i) :: (if x i then trace x yes else trace x no)
  | .equal _ no _ => trace x no

def names (x : Word I) : Tree I Y → Finset Y
  | .output s => s
  | .sign i no yes => if x i then names x yes else names x no
  | .equal u no _ => insert u (names x no)

def record (tree : Tree I Y) (x : Word I) : Record I Y := (tree.trace x, tree.names x)

omit [DecidableEq I] in
theorem caught (tree : Tree I Y) (x : Word I) (t : Y)
    (h : tree.wins t x) : t ∈ tree.names x := by
  induction tree with
  | output s => simpa [wins, names] using h
  | sign i no yes ih jh =>
    cases hbit : x i <;> simp [hbit, names, wins] at h ⊢
    · exact ih h
    · exact jh h
  | equal u no yes ih _ =>
    simp only [names, mem_insert]
    by_cases ht : t = u
    · exact Or.inl ht
    · exact Or.inr (ih (by simpa [wins, ht] using h))

omit [DecidableEq I] [DecidableEq Y] in
theorem follows (tree : Tree I Y) (x : Word I) : fits x (tree.trace x) := by
  induction tree with
  | output => rfl
  | equal _ _ _ ih _ => exact ih
  | sign i _ _ ih jh =>
    cases h : x i <;> simp [fits, trace, h] at ih jh ⊢ <;> assumption

omit [DecidableEq I] in
theorem same (tree : Tree I Y) (x y : Word I) (h : fits y (tree.trace x)) :
    tree.trace y = tree.trace x ∧ tree.names y = tree.names x := by
  induction tree with
  | output => exact ⟨rfl, rfl⟩
  | equal _ no _ ih _ =>
    obtain ⟨h₁,h₂⟩ := ih h
    simp [trace, names, h₁, h₂]
  | sign i no yes ih jh =>
    cases hbit : x i <;> simp [fits, trace, hbit] at h
    · obtain ⟨h₁,h₂⟩ := ih (by simpa [fits] using h.2)
      simp [names, trace, hbit, h.1, h₁, h₂]
    · obtain ⟨h₁,h₂⟩ := jh (by simpa [fits] using h.2)
      simp [names, trace, hbit, h.1, h₁, h₂]

variable [Fintype I]

def leaves (tree : Tree I Y) := univ.image tree.record

theorem leaf (tree : Tree I Y) (r : Record I Y) (hr : r ∈ tree.leaves) (x : Word I) :
    fits x r.1 ↔ tree.record x = r := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hr
  constructor
  · exact fun h => Prod.ext (tree.same y x h).1 (tree.same y x h).2
  · intro h
    rw [←h]
    exact tree.follows x

theorem group (tree : Tree I Y) (w : Word I → ℝ) (g : Record I Y → ℝ) :
    (∑ x, w x * g (tree.record x)) =
    ∑ r ∈ tree.leaves, mass r.1 w * g r := by
  simp only [mass, sum_mul]
  rw [sum_comm (s := tree.leaves)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (tree.record x)]
  · simp [show fits x (tree.record x).1 = true from tree.follows x]
  · intro r hr hne
    rw [if_neg (mt (tree.leaf r hr x).mp (Ne.symm hne)), zero_mul]
  · exact fun h => (h (mem_image_of_mem _ (mem_univ _))).elim

end Tree

theorem adaptive [Fintype I] [Fintype Y]
    (tree : Tree I Y) (law : Y → Word I → ℝ) (ref : Word I → ℝ)
    (K : ℕ → ℝ)
    (pos : ∀ t x, 0 ≤ law t x)
    (dom : ∀ (t : Y) (c : History I),
      mass c (law t) ≤ K (width c) * mass c ref) :
    (∑ t, ∑ x, if tree.wins t x then law t x else 0) ≤
      ∑ x, ref x * K (width (tree.trace x)) * (tree.names x).card := by
  let g (t : Y) (r : Record I Y) : ℝ := if t ∈ r.2 then 1 else 0
  calc
    _ ≤ ∑ t, ∑ x, law t x * g t (tree.record x) := by
      refine sum_le_sum fun t _ => sum_le_sum fun x _ => ?_
      by_cases h : tree.wins t x
      · simp [g, Tree.record, h, tree.caught x t h]
      · simp only [if_neg h]
        exact mul_nonneg (pos _ _) (by unfold g; split <;> simp)
    _ = ∑ r ∈ tree.leaves, ∑ t ∈ r.2, mass r.1 (law t) := by
      simp_rw [tree.group]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp [g]
    _ ≤ ∑ r ∈ tree.leaves, mass r.1 ref * (K (width r.1) * (r.2.card : ℝ)) := by
      refine sum_le_sum fun r _ => ?_
      calc
        _ ≤ ∑ _t ∈ r.2, K (width r.1) * mass r.1 ref :=
            sum_le_sum fun t _ => dom t r.1
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ac_rfl
    _ = _ := by
      rw [←tree.group ref (fun r => K (width r.1) * (r.2.card : ℝ))]
      simp only [Tree.record, mul_assoc]

/-- Before the next distinct guess, all but the already tried targets still pay. -/
theorem stopped (m d : ℕ) (hd : d ≤ m) :
    ((m : ℝ) + 1)*d ≤ 2*∑ i ∈ range d, ((m : ℝ)-i) := by
  have formula (k : ℕ) : 2*∑ i ∈ range k, ((m : ℝ)-i) =
      (k : ℝ)*(2*m+1-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  rw [formula]
  have le : (d : ℝ) ≤ m := Nat.cast_le.mpr hd
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr le)]

#print axioms Tree.caught
#print axioms Tree.follows
#print axioms Tree.same
#print axioms Tree.leaf
#print axioms Tree.group
#print axioms adaptive
#print axioms stopped
end AdaptiveFourier
