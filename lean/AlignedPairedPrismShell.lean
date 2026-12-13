import PairedPrismRowSymmetry
import ShortParityTernaryRadius

/-! Align exact physical shells, then move one observed row on the first address. -/
namespace AlignedPairedPrismShell
open ShortParity PairedReachedSyndromes PairedPrismRowSymmetry

variable {n m : Nat}

private theorem fitsLength (x : Mask n) : weight x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have prev := ih (tailMask x)
    rw [weight]
    split <;> omega

/-- Mark i positions on the support of v, and h positions off it. -/
theorem fill (v : Mask n) (i h : Nat) (ok : i ≤ weight v) (room : h + weight v ≤ n) :
    ∃ x, weight x = i + h ∧ weight (sx x v) = weight v - i + h := by
  induction n generalizing i h with
  | zero =>
    simp only [weight] at ok room
    exact ⟨emptyMask, by simp [weight]; omega, by simp [weight]; omega⟩
  | succ n ih =>
    have head : headBit (v 0) (tailMask v) = v := by
      funext j
      cases j using Fin.cases <;> simp [headBit, tailMask]
    have w := weighed (v 0) (tailMask v)
    rw [head] at w
    cases bit : v 0 with
    | false =>
      simp [bit] at w
      have tailBound := fitsLength (tailMask v)
      obtain ⟨x, left, right⟩ := ih (tailMask v) i (h-1) (by omega) (by omega)
      refine ⟨headBit (decide (0 < h)) x, ?_, ?_⟩
      · rw [weighed, left]; simp; split <;> omega
      · rw [← head, consXor, weighed, weighed, right, bit, Bool.xor_false]
        simp; split <;> omega
    | true =>
      simp [bit] at w
      obtain ⟨x, left, right⟩ := ih (tailMask v) (i-1) h (by omega) (by omega)
      refine ⟨headBit (decide (0 < i)) x, ?_, ?_⟩
      · rw [weighed, left]; simp; split <;> omega
      · rw [← head, consXor, weighed, weighed, right, bit, Bool.xor_true]
        by_cases hi : 0 < i <;> simp [hi] <;> omega

/-- The public pair at every admissible radius, with the first arm heavier on odd shifts. -/
theorem central (v : Mask n) (r : Nat) (fits : weight v ≤ 2*r) (room : 2*r ≤ n) :
    ∃ x, weight x = r ∧ weight (sx x v) = r - weight v % 2 := by
  obtain ⟨x, a, b⟩ := fill v ((weight v + 1)/2) (r-(weight v+1)/2) (by omega) (by omega)
  exact ⟨x, by omega, by omega⟩

/-- Use the physical columns as rows of a transposed system. -/
theorem parity (X : System n m) (degree : ∀ j, weight (X.row j) = 3)
    (x y : Mask n) :
    weight (sx (boundary X x) (boundary X y)) % 2 = (weight x + weight y) % 2 := by
  rw [← boundary_sx, boundary_parity degree]
  clear X degree
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := ih (tailMask x) (tailMask y)
    change ((if x 0 ^^ y 0 then 1 else 0) + weight (sx (tailMask x) (tailMask y))) % 2 =
      ((if x 0 then 1 else 0) + weight (tailMask x) +
        ((if y 0 then 1 else 0) + weight (tailMask y))) % 2
    cases x 0 <;> cases y 0 <;> simp <;> omega

def pair (M : Mask n → Mask m) (v : Mask n) (a b : Nat) (s : Mask m) :=
  ∃ x y, weight x = a ∧ weight y = b ∧ M x = s ∧ M y = sx s (M v)

/-- Unequal arms keep their own prescribed weights under the same row exchange. -/
theorem exchange
    (M : Mask n → Mask m) (linear : ∀ x y, M (sx x y) = sx (M x) (M y))
    (P : Mask n → Mask n) (addP : ∀ x y, P (sx x y) = sx (P x) (P y))
    (fixed : ∀ x, M x = emptyMask → P x = x)
    (pre : Mask m → Mask n) (right : ∀ x, M (pre (M x)) = M x)
    (inv : ∀ x, P (P x) = x) (wt : ∀ x, weight (P x) = weight x)
    (i j : Fin m) (test : ∀ x, M (P x) i = M x j)
    (v : Mask n) (unchanged : P v = v)
    (a b : Nat) (s : Mask m) (h : pair M v a b s) :
    let f := induced M P pre
    pair M v a b (f s) ∧ f (f s) = s ∧ f s i = s j := by
  obtain ⟨x, y, hx, hy, rfl, eq⟩ := h
  have map := wellDefined M linear P addP fixed pre right
  have h' := map y
  rw [eq, ← linear, map, addP, unchanged, linear] at h'
  dsimp only
  rw [map, map, inv]
  exact ⟨⟨P x, P y, (wt x).trans hx, (wt y).trans hy, rfl, h'.symm⟩, rfl, test x⟩

#print axioms fill
#print axioms central
#print axioms parity
#print axioms exchange

end AlignedPairedPrismShell
