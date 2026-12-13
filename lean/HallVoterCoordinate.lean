/- A changing edge has a parallel edge with the same ordered labels.
   The hypotheses are the two endpoint budgets of at most one change.
   No structure or decidable equality on labels is needed. -/
namespace HallVoterCoordinate

variable {W : Type}

theorem square {u v a b : W} (d : u ≠ v)
    (left : u ≠ v → u = a) (right : v ≠ u → v = b) :
    a = u ∧ b = v ∧ a ≠ b := by
  have l := left d
  have r := right (Ne.symm d)
  exact ⟨l.symm, r.symm, fun e => d (l.trans (e.trans r.symm))⟩

/-- Follow edges parallel to a changing one. The two landing points
at every step satisfy the same one-change constraint. -/
theorem parallel (u v : Nat → W) (d : u 0 ≠ v 0)
    (left : ∀ i, u i ≠ v i → u i = u (i+1))
    (right : ∀ i, v i ≠ u i → v i = v (i+1)) (n : Nat) :
    u n = u 0 ∧ v n = v 0 ∧ u n ≠ v n := by
  induction n with
  | zero => exact ⟨rfl, rfl, d⟩
  | succ i ih =>
    obtain ⟨a,b,c⟩ := square ih.2.2 (left i) (right i)
    exact ⟨a.trans ih.1, b.trans ih.2.1, c⟩

/-- In the losing box, the two mixed high assignments require the
same exceptional profile. Its one actual report cannot serve both. -/
theorem incompatible {X : Type} (reply : X → W) {x y : X} {bad u v : W}
    (single : ∀ i j, reply i ≠ bad → reply j ≠ bad → i = j)
    (uv : u ≠ v) (a : u ≠ bad) (b : v ≠ bad)
    (first : reply x = u) (second : reply y = v) : False := by
  have e := single x y (fun h => a (first.symm.trans h)) (fun h => b (second.symm.trans h))
  exact uv (first.symm.trans ((congrArg reply e).trans second))

#print axioms square
#print axioms parallel
#print axioms incompatible
end HallVoterCoordinate
