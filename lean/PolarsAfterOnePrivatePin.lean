import ResolvingMixedFlagLabels

namespace PolarsAfterOnePrivatePin
open ResolvingMixedFlagLabels

variable {D : Type}

/-- A single lost direction describes exactly the kernel of polar restriction.
The operation and the linearity laws are explicit to avoid a library dependency. -/
theorem lost (plus : D → D → D) (L : D → Bool) (B : D → D → Bool)
    (lin : ∀ x y, L (plus x y) = xor (L x) (L y))
    (left : ∀ x y z, B (plus x y) z = xor (B x z) (B y z))
    (right : ∀ x y z, B x (plus y z) = xor (B x y) (B x z))
    (symm : ∀ x y, B x y = B y x) (alt : ∀ x, B x x = false)
    (d : D) (one : L d = true) :
    (∀ x y, L x = false → L y = false → B x y = false) ↔
      B = wedge L (B d) := by
  constructor
  · intro van
    let trim (x : D) := if L x then plus x d else x
    have zero : ∀ x, L (trim x) = false := by
      intro x
      unfold trim
      cases hx : L x <;> simp [lin, hx, one]
    funext x y
    have h := van _ _ (zero x) (zero y)
    unfold trim at h
    unfold wedge
    cases hx : L x <;> cases hy : L y <;>
      simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, left, right,
        alt, symm x d] at h <;>
      revert h <;> cases B x y <;> cases B d x <;> cases B d y <;> decide
  · intro eq x y hx hy
    rw [show B x y = wedge L (B d) x y from congrFun (congrFun eq x) y]
    simp [wedge, hx, hy]

private theorem recover (a b c d u v : Bool) (ok : xor (a && d) (b && c) = true) :
    xor (c && xor (a && v) (b && u)) (a && xor (c && v) (d && u)) = u := by
  revert ok
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> decide

/-- One nonzero alternating minor recovers both factors from two contractions. -/
theorem both (P : (D → Bool) → Prop) (zero : P (fun _ => false))
    (add : ∀ a b, P a → P b → P (fun t => xor (a t) (b t)))
    (p q : D → Bool) (x y : D) (nz : wedge p q x y = true)
    (cx : P (wedge p q x)) (cy : P (wedge p q y)) :
    P p ∧ P q := by
  have keep (e : Bool) (r : D → Bool) (h : P r) : P (fun t => e && r t) := by
    cases e <;> simp [h, zero]
  have one (r : D → Bool)
      (eq : ∀ z, xor (r y && wedge p q x z) (r x && wedge p q y z) = r z) :
      P r := by
    have t := add _ _ (keep (r y) _ cx) (keep (r x) _ cy)
    exact (funext eq) ▸ t
  constructor
  · exact one p (fun z => recover _ _ _ _ _ _ nz)
  · apply one
    intro z
    have t := recover (q x) (p x) (q y) (p y) (q z) (p z) (by
      simpa only [wedge, Bool.xor_comm] using nz)
    simpa only [wedge, Bool.xor_comm] using t

#print axioms lost
#print axioms both
end PolarsAfterOnePrivatePin
