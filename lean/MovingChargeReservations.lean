import Std

namespace MovingChargeReservations

def ones (xs : List Bool) : Nat := xs.count true

theorem fill (k j : Nat) (xs : List Bool)
    (budget : xs.length ≤ k) (extra : j ≤ 13) :
    ∃ more : List Bool, (xs ++ more).length = 2*k+13 ∧
      ones (xs ++ more) = k+j ∧
      k-ones xs ≤ ones more ∧
      k-(xs.length-ones xs) ≤ more.length-ones more := by
  have lim : ones xs ≤ xs.length := List.count_le_length
  refine ⟨List.replicate (k+j-ones xs) true ++
           List.replicate (k+13-j-(xs.length-ones xs)) false, ?_⟩
  simp only [List.length_append, List.length_replicate, ones, List.count_append,
             List.count_replicate, beq_self_eq_true, if_true, Bool.false_eq_true, if_false]
  unfold ones at lim
  simp
  omega

theorem flexible (k : Nat) (xs : List Bool) (hk : k % 15 = 0) (budget : xs.length ≤ k) :
    (∃ a : List Bool, (xs++a).length = 2*k+13 ∧
       ones (xs++a) = k+2 ∧ (ones (xs++a)+1) % 3 = 0 ∧ (ones (xs++a)+1) % 5 ≠ 0) ∧
    (∃ b : List Bool, (xs++b).length = 2*k+13 ∧
       ones (xs++b) = k+4 ∧ (ones (xs++b)+1) % 3 ≠ 0 ∧ (ones (xs++b)+1) % 5 = 0) := by
  obtain ⟨a, ha, ea, _⟩ := fill k 2 xs budget (by decide)
  obtain ⟨b, hb, eb, _⟩ := fill k 4 xs budget (by decide)
  exact ⟨⟨a, ha, ea, by omega⟩, ⟨b, hb, eb, by omega⟩⟩

-- A later call can discard arbitrary earlier reservations. Its new
-- reservations may depend on the earlier replies.
inductive Transcript : Nat → List Bool → Prop
  | start : Transcript 0 []
  | step {u xs} (old : Transcript u xs) (keep fresh : List Bool)
      (smaller : keep.Sublist xs) (cost : fresh.length ≤ 4) :
      Transcript (u+1) (keep++fresh)

theorem bound {u : Nat} {xs : List Bool} (seen : Transcript u xs) :
    xs.length ≤ 4*u := by
  induction seen with
  | start => simp
  | step _ keep fresh smaller cost ih =>
    have h := smaller.length_le
    rw [List.length_append]
    omega

theorem online {k u : Nat} {xs : List Bool} (seen : Transcript u xs)
    (limit : u ≤ k/4) (j : Nat) (h : j ≤ 13) :
    ∃ more : List Bool, (xs ++ more).length = 2*k+13 ∧
      ones (xs ++ more) = k+j ∧
      k-ones xs ≤ ones more ∧
      k-(xs.length-ones xs) ≤ more.length-ones more := by
  have cost := bound seen
  exact fill k j xs (by omega) h

theorem jointly (k b c w : Nat) (hk : k % 15 = 0) (hb : b ≤ 1) (hc : c ≤ 1)
    (lo : k ≤ w) (hi : w ≤ k+13)
    (three : (b+c+w) % 3 = 0) (five : (b+c+w) % 5 = 0) :
    b = c ∧ w = k+13*c := by
  omega

#print axioms fill
#print axioms flexible
#print axioms bound
#print axioms online
#print axioms jointly

end MovingChargeReservations
