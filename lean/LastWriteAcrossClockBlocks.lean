import Std.Tactic

/-!
The blocks in the list run from newest to oldest. Each covers one
interval of tape cells. Cell addresses below use a common offset, so
the finite visited portion of a two-way tape has natural addresses.
-/
namespace LastWrite

structure Band where
  lo : Nat
  hi : Nat

def label : List Band → Nat → Nat
  | [], _ => 0
  | b :: bs, j =>
    if b.lo ≤ j ∧ j ≤ b.hi then bs.length + 1 else label bs j

/-- Every earlier block visiting this cell is no later than its label.
The cell cover may overestimate the set of visits. -/
theorem covered (bs : List Band) (i j : Nat) (hi : i < bs.length)
    (inside : bs[i].lo ≤ j ∧ j ≤ bs[i].hi) :
    bs.length - i ≤ label bs j := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      have active : b.lo ≤ j ∧ j ≤ b.hi := by simpa using inside
      simp [label, active]
    | succ i =>
      have hj : i < bs.length := by simpa using hi
      have low := ih i hj (by simpa using inside)
      simp only [List.length_cons, label]
      split <;> omega

/-- Time zero and block zero are reserved for initial contents.
In the external case the local rule checks just the reported source
block and the current block. No assumption on intervening blocks
other than the upper bound supplied by their cell intervals. -/
theorem noSkippedVisit (cell block : Nat → Nat) (t u last : Nat)
    (mono : ∀ i j, i ≤ j → block i ≤ block j)
    (init : block 0 = 0) (pos : ∀ i, 0 < i → 0 < block i)
    (upper : ∀ r, 0 < r → r < t → cell r = cell t →
      block r = block t ∨ block r ≤ last)
    (source : block u = block t ∨ block u = last)
    (check : ∀ r, u < r → r < t →
       block r = block t ∨ (u ≠ 0 ∧ block r = block u) → cell r ≠ cell t) :
    ∀ r, u < r → r < t → cell r ≠ cell t := by
  intro r ur rt same
  have pr : 0 < r := by omega
  have lo := mono u r (by omega)
  have hi := mono r t (by omega)
  have positive := pos r pr
  have top := upper r pr rt same
  apply check r ur rt _ same
  by_cases zu : u = 0
  · subst u
    left
    omega
  · rcases top with eq | small
    · exact Or.inl eq
    · omega

/-- A boundary is counted at x if cells x and x+1 have different labels. -/
def boundary (bs : List Band) (x : Nat) : Nat :=
  if label bs x = label bs (x+1) then 0 else 1

def cut (b : Band) (bs : List Band) (x : Nat) : Nat :=
  if b.lo ≤ x ∧ x < b.hi then boundary bs x else 0

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

def count (n : Nat) : List Band → Nat
  | [] => 0
  | b :: bs => count n bs + (1 + sum (cut b bs) n)

def edge (e x : Nat) : Nat := if x + 1 = e then 1 else 0

theorem point (b : Band) (bs : List Band) (x : Nat) :
    cut b bs x + boundary (b :: bs) x ≤ boundary bs x +
      edge b.lo x + edge (b.hi+1) x := by
  by_cases internal : b.lo ≤ x ∧ x < b.hi
  · have a : b.lo ≤ x ∧ x ≤ b.hi := by omega
    have c : b.lo ≤ x+1 ∧ x+1 ≤ b.hi := by omega
    rw [cut, if_pos internal]
    have zero : boundary (b :: bs) x = 0 := by simp [boundary, label, a, c]
    omega
  have trivial : boundary (b :: bs) x ≤ 1 := by unfold boundary; split <;> omega
  have clear : cut b bs x = 0 := by simp [cut, internal]
  by_cases left : x + 1 = b.lo
  · have paid : edge b.lo x = 1 := by simp [edge, left]
    omega
  by_cases right : x + 1 = b.hi + 1
  · have paid : edge (b.hi+1) x = 1 := by simp [edge, right]
    omega
  have a : ¬(b.lo ≤ x ∧ x ≤ b.hi) := by omega
  have c : ¬(b.lo ≤ x+1 ∧ x+1 ≤ b.hi) := by omega
  have eq : boundary (b :: bs) x = boundary bs x := by simp [boundary, label, a, c]
  omega

theorem one (e n : Nat) : sum (edge e) n ≤ 1 ∧ (n < e → sum (edge e) n = 0) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum]
    unfold edge at *
    split <;> omega

theorem step (b : Band) (bs : List Band) (n : Nat) :
    sum (cut b bs) n + sum (boundary (b :: bs)) n ≤ sum (boundary bs) n + 2 := by
  have aux (r : Nat) :
      sum (cut b bs) r + sum (boundary (b :: bs)) r ≤ sum (boundary bs) r +
        sum (edge b.lo) r + sum (edge (b.hi+1)) r := by
    induction r with
    | zero => simp [sum]
    | succ r ih =>
      have := point b bs r
      simp only [sum]
      omega
  have := aux n
  have := (one b.lo n).1
  have := (one (b.hi+1) n).1
  omega

theorem potential (bs : List Band) (n : Nat) :
    count n bs + sum (boundary bs) n ≤ 3 * bs.length := by
  induction bs with
  | nil =>
    have zero : sum (boundary []) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [sum, ih, boundary, label]
    simp [count, zero]
  | cons b bs ih =>
    have := step b bs n
    rw [List.length_cons, count]
    omega

/-- For nonempty bands in 0..n the count is the number of run
intersections, including those reading from the initial tape. -/
theorem linear (b : Band) (bs : List Band) (n : Nat) :
    count n (b :: bs) ≤ 3 * (b :: bs).length - 2 := by
  have le : sum (cut b bs) n ≤ sum (boundary bs) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [sum, sum]
      unfold cut at *
      split <;> omega
  have := potential bs n
  rw [List.length_cons, count]
  omega

end LastWrite

#print axioms LastWrite.covered
#print axioms LastWrite.noSkippedVisit
#print axioms LastWrite.linear
