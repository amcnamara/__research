/-!
Exact integer accounting for branching on distinct labels. The last lemma
implements the coefficient check after imposing even parity on the guards.
-/
namespace SharingANormalSearchBudget

def survives : Nat → List Nat → Prop
  | budget, [] => 1 ≤ budget
  | budget, a :: tail => a ≤ budget ∧ survives (budget / a) tail

def cost : List Nat → Nat
  | [] => 1
  | a :: tail => a * cost tail

theorem criterion (path : List Nat) (pos : ∀ a ∈ path, 0 < a) (b : Nat) :
    survives b path ↔ cost path ≤ b := by
  induction path generalizing b with
  | nil => simp [survives, cost]
  | cons a tail ih =>
    have ha := pos a (by simp)
    have ht : ∀ t ∈ tail, 0 < t := fun t hm => pos t (by simp [hm])
    have hp : 1 ≤ cost tail := by
      clear pos ih
      induction tail with
      | nil => exact Nat.le_refl 1
      | cons x xs h =>
        exact Nat.mul_pos (ht x (by simp)) (h (fun v hv => ht v (by simp [hv])))
    rw [survives, ih ht, Nat.le_div_iff_mul_le ha, cost, Nat.mul_comm (cost tail)]
    exact ⟨And.right,fun h =>
       ⟨Nat.le_trans (by simpa using Nat.mul_le_mul_left a hp) h,h⟩⟩

theorem oneLayer (parents : List (Nat × Nat)) :
    (parents.map (fun p => (p.1 / p.2)*p.2)).sum ≤
    (parents.map Prod.fst).sum := by
  induction parents with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    exact Nat.add_le_add (Nat.div_mul_le_self p.1 p.2) ih

/-- For distinct nonzero affine forms, a linear combination of guarded
forms cannot have every pair difference zero unless all coefficients vanish. -/
theorem guardPair {X : Type} (f g : X → Bool) (s t : Bool)
    (nonzero : ∃ x, f x = true)
    (different : ∃ x, f x ≠ g x)
    (agree : ∀ x, (s && f x) = (t && g x)) : s = false := by
  cases s with
  | false => rfl
  | true =>
    cases t with
    | false =>
      obtain ⟨x,h⟩ := nonzero
      have e := agree x
      rw [h] at e
      contradiction
    | true =>
      obtain ⟨x,h⟩ := different
      exact False.elim (h (agree x))

#print axioms criterion
#print axioms oneLayer
#print axioms guardPair
end SharingANormalSearchBudget
