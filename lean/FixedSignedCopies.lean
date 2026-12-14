import Std

namespace FixedSignedCopies

/-- Translation of the positive-count rule with inverses of two. -/
theorem counts (q c length : Nat) (prime : q = 3 ∨ q = 5) (small : c < q)
    (width : length + 1 = q ∨ length = q) :
    let p := ((c+length) * ((q+1)/2)) % q
    p ≤ length ∧ (2*p + q - length) % q = c := by
  rcases prime with rfl|rfl <;> dsimp <;> omega

/-- With two fewer copies there is at least one residue missing.
Take the value represented by a positive count length+1. -/
theorem tooShort (q length : Nat) (prime : q = 3 ∨ q = 5) (small : length+1 < q) :
    ∃ c < q, ∀ p ≤ length, (2*p+q-length) % q ≠ c := by
  refine ⟨(length+2)%q, ?_, ?_⟩
  · exact Nat.mod_lt _ (by omega)
  · intro p hp
    rcases prime with rfl|rfl <;> omega

/-- Complementation adds a multiple of both moduli, including
on the two constant positions. -/
theorem signedSum (q : Int) (prime : q = 3 ∨ q = 5)
    (positive negative tally : Int) :
    (positive*(tally+1)+negative*(134-tally)) % q =
    ((positive-negative)*(tally-59)) % q := by
  have h : positive*(tally+1)+negative*(134-tally) =
      (positive-negative)*(tally-59) + (60*positive+75*negative) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one]
    rw [Int.mul_comm positive 59, Int.mul_comm negative 59, Int.mul_comm negative 134]
    omega
  rw [h]
  rcases prime with rfl|rfl <;> omega

/-- Each new link is counted at the outgoing end, and its
complement at the next incoming end. -/
theorem links (q : Int) (data outflow : List Int) :
    (data.sum + outflow.sum + (outflow.map (fun t => q-t)).sum) % q = data.sum % q := by
  have h : outflow.sum + (outflow.map (fun t => q-t)).sum = q * outflow.length := by
    induction outflow with
    | nil => simp
    | cons a rest ih =>
      simp only [List.sum_cons, List.map_cons, List.length_cons, Int.natCast_add,
        Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
  rw [Int.add_assoc, h, Int.add_mul_emod_self_left]

#print axioms counts
#print axioms tooShort
#print axioms signedSum
#print axioms links

end FixedSignedCopies
