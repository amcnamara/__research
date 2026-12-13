import Std

namespace GuardedPrismInspection

/-- Count tapes on which the given predicate holds, retaining repeated tickets. -/
def hits {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | t::ts => (f t).toNat + hits f ts

/-- On a common tape the two answers agree until requesting the next item. -/
theorem beforeRead {α : Type} (short long ask : α → Bool)
    (agree : ∀ t, ask t = false → short t = long t) (ts : List α) :
    hits short ts ≤ hits long ts + hits ask ts := by
  induction ts with
  | nil => simp [hits]
  | cons t ts ih =>
    simp only [hits]
    cases h : ask t with
    | false => rw [agree t h]; omega
    | true =>
      have hh : (short t).toNat ≤ 1 := by cases short t <;> decide
      simp only [Bool.toNat_true]
      omega

/-- Lengths j-1 and m on the same finite tape space. Indicators track
    the default. The necessary read probability is at least 1/j-1/(m+1). -/
theorem necessary {α : Type} (short long ask : α → Bool)
    (agree : ∀ t, ask t = false → short t = long t) (ts : List α)
    (j m : Nat)
    (left : hits short ts * j = ts.length)
    (right : hits long ts * (m+1) = ts.length) :
    ts.length * (m+1) ≤ ts.length * j + hits ask ts * j * (m+1) := by
  have h := Nat.mul_le_mul_right (m+1) (Nat.mul_le_mul_right j
    (beforeRead short long ask agree ts))
  rw [left, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (hits long ts), right] at h
  exact h

/-- Count when every short default retained by the long stream is identical,
    and the only reads are the default-to-marked interval. -/
theorem sharp {α : Type} (short long ask : α → Bool) (ts : List α)
    (partition : ∀ t, (short t).toNat = (long t).toNat + (ask t).toNat)
    (j m : Nat)
    (left : hits short ts * j = ts.length)
    (right : hits long ts * (m+1) = ts.length) :
    ts.length * (m+1) = ts.length * j + hits ask ts * j * (m+1) := by
  have eq (ls : List α) : hits short ls = hits long ls + hits ask ls := by
    induction ls with
    | nil => rfl
    | cons t ts ih =>
      simp only [hits, partition t, ih]
      omega
  calc
    _ = hits short ts * j * (m+1) := by rw [left]
    _ = _ := by
      rw [eq ts, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (hits long ts), right]

/-- The marked numerator after exhausting A guaranteed alternatives, with
    H added at cost only on survival. Clear (A+1)(A+1+H). -/
theorem late (A H : Nat) :
    A*(A+1+H)+H = (A+H)*(A+1) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm H A]
  omega

/-- The number of hard probes paid on the slow branch in expectation
    is A/(A+1). Uniform rejection uses A/(A+1+H). -/
theorem cost (A H : Nat) : A < A+1 ∧ A < A+1+H ∧ 1+2*A < 2*(A+1+H) := by
  omega

#print axioms beforeRead
#print axioms necessary
#print axioms sharp
#print axioms late
#print axioms cost
end GuardedPrismInspection
