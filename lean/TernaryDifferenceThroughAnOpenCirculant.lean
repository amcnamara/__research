import Std

namespace OpenCirculant

def plus (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, by omega⟩
def minus (a b : Fin 3) : Fin 3 := ⟨(a.val + 3 - b.val) % 3, by omega⟩
def neg (a : Fin 3) : Fin 3 := minus 0 a

theorem boundary (u v : Fin 3) : minus u v = neg u → v = neg u := by
  have U : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have V : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases U with rfl|rfl|rfl <;> rcases V with rfl|rfl|rfl <;> decide

theorem distinct (d : Fin 3) : d ≠ 0 → d ≠ neg d ∧ minus d d ≠ neg d := by
  have U : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases U with rfl|rfl|rfl <;> decide

theorem eitherConstant (r : Nat → Fin 3) (n : Nat) (d : Fin 3)
    (nz : d ≠ 0) (last : r n = minus d (r 0))
    (step : ∀ i, i < n → r i = d ∨ r (i+1) = neg d) :
    (∀ i, i < n → r i = d) ∨ (∀ i, i < n → r i = neg d) := by
  by_cases H : r 0 = d
  · left
    have endneq : r n ≠ neg d := by
      rw [last,H]
      exact (distinct d nz).2
    have f : ∀ j, j ≤ n → r (n-j) ≠ neg d := by
      intro j
      induction j with
      | zero => exact fun _ => endneq
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        have h := step (n-(j+1)) (by omega)
        rw [show n - (j+1) + 1 = n-j by omega] at h
        rw [h.resolve_right a]
        exact (distinct d nz).1
    intro i hi
    have a := f (n-(i+1)) (by omega)
    rw [show n - (n-(i+1)) = i+1 by omega] at a
    exact (step i hi).resolve_right a
  · right
    have g : ∀ i, i ≤ n → r i ≠ d := by
      intro i
      induction i with
      | zero => exact fun _ => H
      | succ i ih =>
        intro hi
        rw [(step i hi).resolve_left (ih (by omega))]
        exact Ne.symm (distinct d nz).1
    have q : ∀ i, 0 < i → i ≤ n → r i = neg d := by
      rintro (_|i) hi h
      · omega
      · exact (step i h).resolve_left (g i (by omega))
    rintro (_|i) hi
    · have hn := q n hi (by omega)
      rw [last] at hn
      exact boundary d _ hn
    · exact q _ (by omega) (by omega)

theorem triple (a d : Fin 3) : plus (plus (plus a d) d) d = a := by
  have U : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have V : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases U with rfl|rfl|rfl <;> rcases V with rfl|rfl|rfl <;> decide

theorem normalize (a b : Fin 3) :
    (a ≠ b → minus a b ≠ 0) ∧ (neg a = b → (a = 0 ↔ b = 0)) := by
  have U : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have V : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases U with rfl|rfl|rfl <;> rcases V with rfl|rfl|rfl <;> decide

theorem indicator (k : Nat) (a b : Fin 3) (w r : Nat → Fin 3)
    (first : w 0 = b) (final : w (3*k) = neg a)
    (diff : ∀ i, i < 3*k → w (i+1) = plus (w i) (r i))
    (last : r (3*k) = minus (minus a b) (r 0))
    (step : ∀ i, i < 3*k → r i = minus a b ∨ r (i+1) = neg (minus a b)) :
    a = 0 ↔ b = 0 := by
  by_cases ab : a = b
  · rw [ab]
  have nz : minus a b ≠ 0 := (normalize a b).1 ab
  have closed (d : Fin 3) (same : ∀ i, i < 3*k → r i = d) : w (3*k) = b := by
    have f : ∀ j, j ≤ k → w (3*j) = b := by
      intro j
      induction j with
      | zero => exact fun _ => first
      | succ j ih =>
        intro hj
        rw [show 3 * (j+1) = 3*j+2+1 by omega,
            diff (3*j+2) (by omega), diff (3*j+1) (by omega), diff (3*j) (by omega),
            same (3*j+2) (by omega), same (3*j+1) (by omega), same (3*j) (by omega), triple]
        exact ih (by omega)
    exact f k (by omega)
  have t := eitherConstant r (3*k) (minus a b) nz last step
  have z := t.elim (closed _) (closed _)
  rw [final] at z
  exact (normalize a b).2 z

theorem cell (d x y z : Fin 3) :
    (minus (minus d x) y = x ∨ minus (minus d y) z = z) ↔
    (minus y x = d ∨ minus z y = neg d) := by
  have D : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have X : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have Y : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  have Z : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases D with rfl|rfl|rfl <;> rcases X with rfl|rfl|rfl <;>
    rcases Y with rfl|rfl|rfl <;> rcases Z with rfl|rfl|rfl <;> decide

#print axioms cell
#print axioms indicator

end OpenCirculant
