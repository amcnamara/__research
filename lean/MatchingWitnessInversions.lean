import MatchingHalfCliqueDual

/-! A strict output decrease in a shared De Morgan program lowers the binary integer
    formed by its actual NOT outputs in topological order. -/
namespace MatchingWitnessInversions
open MatchingHalfCliqueDual

abbrev Below (x y : Nat → Bool) := ∀ i, x i = true → y i = true

def cost (gs : List Gate) := (gs.map Gate.inversions).sum

def signature (wire : Nat) (x : Nat → Bool) : List Gate → Nat
  | [] => 0
  | g :: gs =>
    (if g.inversions = 1 ∧ g.read x = true then 2^(cost gs) else 0) +
      signature (wire+1) (install x wire (g.read x)) gs

theorem bounded (gs : List Gate) (w : Nat) (x : Nat → Bool) :
    signature w x gs < 2^(cost gs) := by
  induction gs generalizing w x with
  | nil => simp [signature, cost]
  | cons g gs ih =>
    have h := ih (w+1) (install x w (g.read x))
    have hc : cost (g :: gs) = g.inversions + cost gs := rfl
    rw [hc]
    by_cases one : g.inversions = 1
    · rw [one, Nat.pow_add, Nat.pow_one, signature]
      split <;> omega
    · have zero : g.inversions = 0 := by cases g <;> simp_all [Gate.inversions]
      simpa only [signature, zero, Nat.zero_ne_one, false_and, if_false, Nat.zero_add] using h

theorem install_below {x y : Nat → Bool} (h : Below x y) (w : Nat)
    {a b : Bool} (hab : a = true → b = true) : Below (install x w a) (install y w b) := by
  intro i
  by_cases eq : i = w <;> simp only [install, eq, if_true, if_false]
  · exact hab
  · exact h i

theorem gate_below (g : Gate) {x y : Nat → Bool} (h : Below x y)
    (ordinary : g.inversions = 0) (yes : g.read x = true) : g.read y = true := by
  cases g with
  | const b => exact yes
  | inv i => contradiction
  | meet i j =>
    have both : x i = true ∧ x j = true := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨h i both.1, h j both.2⟩
  | join i j =>
    rcases Bool.or_eq_true_iff.mp yes with hi | hj
    · exact Bool.or_eq_true_iff.mpr (Or.inl (h i hi))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (h j hj))

theorem drop_or_monotone (gs : List Gate) (w : Nat) (x y : Nat → Bool) (h : Below x y) :
    signature w y gs < signature w x gs ∨
      (signature w y gs = signature w x gs ∧ Below (run w x gs) (run w y gs)) := by
  induction gs generalizing w x y with
  | nil => exact Or.inr ⟨rfl,h⟩
  | cons g gs ih =>
    by_cases same : g.read x = g.read y
    · have step := ih (w+1) _ _
          (install_below h w (a := g.read x) (b := g.read y) (by rw [same]; exact id))
      simpa only [signature, run, same, Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff] using step
    · by_cases ordinary : g.inversions = 0
      · have step := ih (w+1) _ _ (install_below h w (gate_below g h ordinary))
        simpa [signature, run, ordinary] using step
      · cases g with
        | const b | meet _ _ | join _ _ => contradiction
        | inv i =>
          have xi : x i = false := by
            cases hx : x i with
            | false => rfl
            | true => exact False.elim (same (by simp [Gate.read, hx, h i hx]))
          have yi : y i = true := by
            cases hy : y i with
            | false => exact False.elim (same (by simp [Gate.read, xi, hy]))
            | true => rfl
          have lim := bounded gs (w+1) (install y w false)
          left
          simp [signature, Gate.inversions, Gate.read, xi, yi]
          omega

theorem output_drop (gs : List Gate) (w o : Nat) (x y : Nat → Bool) (h : Below x y)
    (was : run w x gs o = true) (now : run w y gs o = false) :
    signature w y gs < signature w x gs := by
  rcases drop_or_monotone gs w x y h with strict | ⟨_,mono⟩
  · exact strict
  · have eq := mono o was
    simp [now] at eq

#print axioms bounded
#print axioms output_drop
end MatchingWitnessInversions
