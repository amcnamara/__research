import Std.Tactic

/-! Descent of the observed signed equations on all six off-diagonal index pairs. -/
namespace ThreeIndexSignedSAT

variable {V : Type} (E : V → V → Bool → Prop)

def Base (v : V → Bool) : Prop :=
  ∀ x y h, E x y h → (v x ^^ v y) = h

def Lift (n : Nat) (v : V → Fin n → Bool) : Prop :=
  ∀ x y h, E x y h → ∀ i j, i ≠ j → (v x i ^^ v y j) = h

private theorem cancelLeft {a b c : Bool} (he : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A common third-color neighbor forces equality of the two copies at the second endpoint. -/
theorem equal_two_copies {w : V → Fin 3 → Bool} (valid : Lift E 3 w)
    {x y : V} {h : Bool} (edge : E x y h) (i j k : Fin 3) (ki : k ≠ i) (kj : k ≠ j) :
    w y i = w y j :=
  cancelLeft ((valid x y h edge k i ki).trans (valid x y h edge k j kj).symm)

theorem descend {w : V → Fin 3 → Bool} (valid : Lift E 3 w) : Base E (fun x => w x 0) := by
  intro x y h edge
  have same := equal_two_copies E valid edge 0 1 2 (by decide) (by decide)
  change (w x 0 ^^ w y 0) = h
  rw [same]
  exact valid x y h edge 0 1 (by decide)

theorem lift_base {v : V → Bool} (valid : Base E v) (n : Nat) :
    Lift E n (fun x _ => v x) := by
  intro x y h edge _ _ _
  exact valid x y h edge

def triangle (x y : Fin 3) (h : Bool) : Prop := x ≠ y ∧ h = true

theorem two_colors_fit_triangle :
    Lift triangle 2 (fun _ i => decide (i.val = 1)) := by
  intro x y h edge i j different
  obtain ⟨_,rfl⟩ := edge
  have ilt := i.isLt
  have jlt := j.isLt
  have unequal : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  by_cases hi : i.val = 1 <;> by_cases hj : j.val = 1 <;> simp_all <;> omega

theorem triangle_has_no_base : ¬ ∃ w, Base triangle w := by
  rintro ⟨w,valid⟩
  have ab := valid 0 1 true ⟨by decide,rfl⟩
  have bc := valid 1 2 true ⟨by decide,rfl⟩
  have ac := valid 0 2 true ⟨by decide,rfl⟩
  cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> simp_all

#print axioms descend
#print axioms two_colors_fit_triangle
#print axioms triangle_has_no_base
end ThreeIndexSignedSAT
