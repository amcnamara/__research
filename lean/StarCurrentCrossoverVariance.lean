import Std.Tactic

namespace StarCurrentCrossoverVariance

/-- Each entry gives a nonempty row count and its integer mass. -/
def mass (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum
def second (xs : List (Nat × Nat)) : Nat := (xs.map fun x => x.2*(x.1*x.1)).sum

theorem gapMoment (xs : List (Nat × Nat)) (d : Nat) (gap : ∀ x ∈ xs, d ≤ x.1) :
    mass xs*(d*d) ≤ second xs := by
  induction xs with
  | nil => simp [mass,second]
  | cons x xs ih =>
    have hd := gap x (by simp)
    have top := Nat.mul_le_mul_left x.2 (Nat.mul_le_mul hd hd)
    have tail := ih (by intro y hy; exact gap y (by simp [hy]))
    simpa [mass,second,Nat.add_mul] using Nat.add_le_add top tail

/-- At a half atom the mass at zero is precisely the total mass of the
positive list. The ordered pair square sum has its two cross terms and
a nonnegative contribution from pairs in the positive list. -/
theorem halfAtomEnergy (xs : List (Nat × Nat)) (d within : Nat)
    (gap : ∀ x ∈ xs, d ≤ x.1) :
    2*(mass xs*mass xs)*(d*d) ≤
      mass xs*second xs + mass xs*second xs + within := by
  have h := Nat.mul_le_mul_left (mass xs) (gapMoment xs d gap)
  have both := Nat.add_le_add h h
  have rearrange : 2*(mass xs*mass xs)*(d*d) =
      mass xs*(mass xs*(d*d)) + mass xs*(mass xs*(d*d)) := by
    rw [Nat.two_mul,Nat.add_mul,Nat.mul_assoc]
  rw [rearrange]
  omega

/-- Direct-summand components with at most their rank in extra rows
occupy no more than twice the total rank of those components. -/
theorem sparseComponents (dims : List (Nat × Nat)) (h : ∀ x ∈ dims, x.2 ≤ x.1) :
    (dims.map (fun x => x.1+x.2)).sum ≤ 2*(dims.map Prod.fst).sum := by
  induction dims with
  | nil => simp
  | cons x xs ih =>
    have now := h x (by simp)
    have tail := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

#print axioms gapMoment
#print axioms halfAtomEnergy
#print axioms sparseComponents

end StarCurrentCrossoverVariance
