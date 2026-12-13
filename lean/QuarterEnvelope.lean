import Std.Tactic

/-! Put the twenty rational masses over one denominator 1000000*n.
A successful scalar extraction is unnecessary in a step whose density
drops. For a positive increase use its squared bound. -/

namespace QuarterEnvelope

def Step (n a b : Nat) : Prop :=
  15625 * ((b-a)*(b-a)) ≤ 256 * (a*(1000000*n-a))

/-- Control a rational update even when the previous upper bound is
above one half. The extra mixed term absorbs any increase of variance. -/
theorem propagate {n a b u : Nat} (v : Nat)
    (bound : a ≤ u*n) (inc : Step n a b)
    (prior : u ≤ 1000000) (up : u ≤ v)
    (quad : 256*(u*(1000000-u)) ≤ 15625*((v-u)*(v-u)))
    (slope : 256*u ≤ 31250*(v-u)) : b ≤ v*n := by
  have hn := Nat.mul_le_mul_right n prior
  have hu := Nat.mul_le_mul_right n up
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le bound
  let h := v - u
  have h0 : h*n = v*n-u*n := Nat.sub_mul _ _ _
  have expand : 1000000*n-a = (1000000-u)*n + s := by
    rw [Nat.sub_mul]
    omega
  have diag : 256*(u*n*((1000000-u)*n)) ≤ 15625*(h*n*(h*n)) := by
    have m := Nat.mul_le_mul_right (n*n) quad
    simpa only [h, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using m
  have cross : 256*(u*n*s) ≤ 31250*(h*n*s) := by
    have m := Nat.mul_le_mul_right (n*s) slope
    simpa only [h, Nat.mul_assoc] using m
  have cap : 15625*((b-a)*(b-a)) ≤ 15625*((h*n+s)*(h*n+s)) := by
    unfold Step at inc
    refine Nat.le_trans inc ?_
    refine Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right _ bound)) ?_
    rw [expand, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_add s, Nat.mul_comm s (h*n)]
    omega
  by_cases le : b-a ≤ h*n+s
  · omega
  · have gt := Nat.lt_of_not_ge le
    have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt gt))
      (Nat.mul_lt_mul_of_pos_left gt (by omega))
    have := Nat.mul_lt_mul_of_pos_left t (show 0 < 15625 by decide)
    omega

/-- For every sequence with common denominator 1000000*n, an initial
mass at most .013 and nineteen updates with factor 16/125 fall short
of the conditional lower bound 15/16. -/
theorem nineteen (n : Nat) (pos : 0 < n) (a : Nat → Nat)
    (h0 : a 0 ≤ 13000*n) (walk : ∀ i, i < 19 → Step n (a i) (a (i+1))) :
    16 * a 19 < 15 * (1000000*n) := by
  have h1 := propagate 27500 h0 (walk 0 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h2 := propagate 48433 h1 (walk 1 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h3 := propagate 75912 h2 (walk 2 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h4 := propagate 109814 h3 (walk 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h5 := propagate 149835 h4 (walk 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h6 := propagate 195520 h5 (walk 5 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h7 := propagate 246285 h6 (walk 6 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h8 := propagate 301434 h7 (walk 7 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h9 := propagate 360171 h8 (walk 8 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h10 := propagate 421618 h9 (walk 9 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h11 := propagate 484827 h10 (walk 10 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h12 := propagate 548798 h11 (walk 11 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h13 := propagate 612493 h12 (walk 12 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h14 := propagate 674853 h13 (walk 13 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h15 := propagate 734813 h14 (walk 14 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h16 := propagate 791317 h15 (walk 15 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h17 := propagate 843333 h16 (walk 16 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h18 := propagate 889860 h17 (walk 17 (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h19 := propagate 929933 h18 (walk 18 (by decide)) (by decide) (by decide) (by decide) (by decide)
  change a 19 ≤ 929933*n at h19
  omega

#print axioms propagate
#print axioms nineteen
end QuarterEnvelope
