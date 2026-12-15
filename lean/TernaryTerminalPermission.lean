import Std

namespace TernaryTerminalPermission

abbrev C := Fin 3

theorem reverse : ∀ m b x : C, m ≠ 0 → m * (m*x + 2*m*b) + b = x := by
  decide

theorem compress (R : C → C → Prop) (a b c d : C)
    (fw : ∀ x, R x (a*x + b)) (bw : ∀ y, R (c*y + d) y) :
    (∃ m k : C, m ≠ 0 ∧ ∀ x, R x (m*x+k)) ∨
    (∃ i j : C, ∀ x y, x = i ∨ y = j → R x y) := by
  by_cases h : a = 0
  · by_cases g : c = 0
    · right
      have zero : ∀ x y : C, 0*x + y = y := by decide
      refine ⟨d,b,?_⟩
      intro x y p
      rcases p with rfl | rfl
      · simpa [g,zero] using bw y
      · simpa [h,zero] using fw x
    · left
      refine ⟨c,2*c*d,g,?_⟩
      intro x
      have H := bw (c*x + 2*c*d)
      rw [reverse c d x g] at H
      exact H
  · exact Or.inl ⟨a,b,h,fw⟩

theorem project (u internal crossing cs cu eps r dim : Nat)
    (e : 2*internal + crossing = 4*u)
    (res : dim + u + r ≤ internal + cs + cu)
    (rank : 2*(cs+cu) ≤ 2*r + crossing + 2*eps) :
    dim ≤ u + eps := by omega

theorem miss : ∀ x : C, (x ≠ 1 ∨ x+2 ≠ 0) ↔ x ≠ 1 := by decide

#print axioms reverse
#print axioms compress
#print axioms project
#print axioms miss

end TernaryTerminalPermission
