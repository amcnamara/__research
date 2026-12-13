import Mathlib.Tactic

namespace GuardedComponentBudget

/-- All immediate residual components at both signs are indexed together.
    The charge counts the excess literals of every branching component. -/
inductive Certified : ℕ → ℕ → Prop where
  | terminal (e : ℕ) : Certified e 0
  | split (e k : ℕ) (w c : Fin k → ℕ)
      (pos : 0 < e) (total : ∑ i, w i ≤ 2*e)
      (half : ∀ i, 2*w i ≤ e)
      (child : ∀ i, Certified (w i) (c i)) :
      Certified e (e + ∑ i, c i)

theorem charge {e c : ℕ} (h : Certified e c) :
    c ≤ (2*e-1)*e := by
  induction h with
  | terminal => simp
  | split e k w c pos total half child ih =>
    have bound : ∑ i, c i ≤ (e-1)*(2*e) := by
      refine le_trans ?_ (Nat.mul_le_mul_left (e-1) total)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (ih i).trans
        (Nat.mul_le_mul_right _ (by have := half i; omega))
    have eq : e+(e-1)*(2*e) = (2*e-1)*e := by
      have hm : e-1+1=e := Nat.sub_add_cancel pos
      have ht : 2*e-1+1=2*e := Nat.sub_add_cancel (by omega)
      nlinarith
    rw [← eq]
    omega

/-- Four distinct proper triples already contradict every joint q-Horn chart.
    a,b and c,d are two disjoint within-group pairs. -/
theorem obstruction (x a b c d : ℤ) (hab : x+a+b ≤ 2) (hcd : x+c+d ≤ 2)
    (hac : (2-x)+(2-a)+(2-c) ≤ 2) (hbd : (2-x)+(2-b)+(2-d) ≤ 2) :
    False := by omega

/-- A branch can touch at most one cell of the current intact path.
    Charge one such cell and the two remaining contiguous subpaths. -/
theorem path_step (a b d : ℕ) (ha : a < 2^d) (hb : b < 2^d) :
    a+1+b < 2^(d+1) := by rw [pow_succ]; omega

#print axioms charge
#print axioms obstruction
#print axioms path_step
end GuardedComponentBudget
