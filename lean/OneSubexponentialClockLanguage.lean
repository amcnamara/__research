import Std.Tactic

/-!
Length delays for a single subexponential language. The slice tester runs
finite searches before changing slices. The time bounds for those searches
and the construction of the compressed machines are external.
-/
namespace PaddedRates

abbrev Word := List Bool

structure Delays where
  slice : Nat → Word → Bool
  decider : Nat → Word → Bool
  found : Nat → Nat → Nat → Bool
  reliable : ∀ i a n, found i a n = true →
    ∃ x, a ≤ x.length ∧ x.length ≤ n ∧ slice i x ≠ decider i x
  eventual : ∀ i a n, ∃ t, n ≤ t ∧ found i a t = true

/-- Index and starting length of the slice assigned to length n. -/
def Delays.stage (D : Delays) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let t := D.stage n
    if D.found t.1 t.2 n then (t.1+1,n+1) else t

def Slow (timeBits : Nat → Nat) : Prop :=
  ∀ q, ∃ n, ∀ m, n ≤ m → q * timeBits m ≤ m

namespace Delays
variable (D : Delays)

def lang (x : Word) : Bool := D.slice (D.stage x.length).1 x

theorem invariant (n : Nat) :
    (D.stage n).1 ≤ n ∧ (D.stage n).2 ≤ n ∧
    (∀ m, (D.stage n).2 ≤ m → m ≤ n → (D.stage m).1 = (D.stage n).1) ∧
    ∀ i, i < (D.stage n).1 → ∃ x, D.lang x ≠ D.decider i x := by
  induction n with
  | zero =>
    simp only [stage,Nat.le_refl,true_and]
    exact ⟨fun m _ le => by rw [show m = 0 by omega,stage],
           fun i lt => (Nat.not_lt_zero i lt).elim⟩
  | succ n ih =>
    obtain ⟨index,start,stable,done⟩ := ih
    by_cases found : D.found (D.stage n).1 (D.stage n).2 n = true
    · have step : D.stage (n+1) = ((D.stage n).1+1,n+1) := by
        rw [stage]
        simp only [found,if_true]
      rw [step]
      refine ⟨Nat.succ_le_succ index,Nat.le_refl _,?_,?_⟩
      · intro m lo hi
        rw [Nat.le_antisymm hi lo, step]
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with e | lt
        · obtain ⟨x,lo,hi,err⟩ := D.reliable _ _ _ found
          exact ⟨x,by unfold lang; rw [stable _ lo hi,e]; exact err⟩
        · exact done i lt
    · have step : D.stage (n+1) = D.stage n := by
        rw [stage]
        simp [found]
      rw [step]
      refine ⟨by omega,by omega,?_,done⟩
      intro m lo hi
      rcases Nat.eq_or_lt_of_le hi with e | lt
      · rw [e, step]
      · exact stable m lo (by omega)

theorem later (n m : Nat) (le : n ≤ m) :
    D.stage m = D.stage n ∨ (D.stage n).1 < (D.stage m).1 := by
  induction m with
  | zero =>
    have h : n = 0 := by omega
    exact .inl (by rw [h])
  | succ m ih =>
    by_cases h : n ≤ m
    · have old := ih h
      rw [stage]
      split
      · right
        rcases old with e | lt
        · rw [e]
          exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt lt
      · exact old
    · exact .inl (by rw [show n = m+1 by omega])

theorem mono (n m : Nat) (le : n ≤ m) : (D.stage n).1 ≤ (D.stage m).1 := by
  rcases D.later _ _ le with e | lt
  · exact Nat.le_of_eq (congrArg Prod.fst e.symm)
  · exact Nat.le_of_lt lt

theorem grows (i : Nat) : ∃ n, i ≤ (D.stage n).1 := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,high⟩ := ih
    obtain ⟨t,le,yes⟩ := D.eventual (D.stage n).1 (D.stage n).2 n
    rcases D.later n t le with e | lt
    · refine ⟨t+1,?_⟩
      rw [stage,e]
      simpa only [yes,if_true] using Nat.succ_le_succ high
    · exact ⟨t,by omega⟩

theorem each_error (i : Nat) : ∃ x, D.lang x ≠ D.decider i x := by
  obtain ⟨n,hn⟩ := D.grows (i+1)
  exact (D.invariant n).2.2.2 i hn

/-- Uniform overhead plus a constant times m/(i+1) in the exponent.
The stage may increase arbitrarily slowly. -/
theorem subexponential (cost : Nat → Nat → Nat) (over : Nat → Nat) (c : Nat)
    (slow : Slow over)
    (rate : ∀ i m, i ≤ m → (i+1) * (cost i m - over m) ≤ c * m) :
    Slow (fun m => cost (D.stage m).1 m) := by
  intro q
  obtain ⟨n,h⟩ := D.grows (2*q*c)
  obtain ⟨a,small⟩ := slow (2*q)
  refine ⟨max a n,?_⟩
  intro m le
  let i := (D.stage m).1
  have budget : 2*q*c ≤ i+1 := by
    have hi := D.mono n m (by omega)
    omega
  have ht := small m (by omega)
  have hd := rate i m (D.invariant m).1
  have tail : 2*q * (cost i m - over m) ≤ m := by
    by_cases pos : 0 < c
    · apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc,Nat.mul_comm c]
      exact Nat.le_trans (Nat.mul_le_mul_right _ budget) hd
    · have low := Nat.le_mul_of_pos_left (cost i m - over m) (Nat.succ_pos i)
      change cost i m - over m ≤ (i+1) * _ at low
      rw [show c = 0 by omega,Nat.zero_mul] at hd
      rw [show cost i m - over m = 0 by omega,Nat.mul_zero]
      exact Nat.zero_le _
  have inc := Nat.mul_le_mul_left (2*q) (show cost i m ≤ over m + (cost i m - over m) by omega)
  rw [Nat.mul_add] at inc
  simp only [Nat.mul_assoc] at inc ht tail
  change q * cost i m ≤ m
  omega

end Delays

/-- A constant term and an arbitrary linear term in the length of a
binary clock label are paid by the very same clock, even at j=1. -/
theorem absorption (b c z k j : Nat) (z0 : 4 ≤ z) (large : b+c ≤ z)
    (hk : 2^z ≤ k) (hj : 1 ≤ j) :
    (b+c*z)*j ≤ k*j ∧ b+c*z ≤ k*j := by
  have sq : ∀ t : Nat, 4 ≤ t → t*t ≤ 2^t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro h
      by_cases e : t = 3
      · subst t
        decide
      have l := ih (by omega)
      have bnd := Nat.mul_le_mul_right t (show 3 ≤ t by omega)
      rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
      omega
  have le : b + c*z ≤ k := by
    have a := Nat.mul_le_mul_right z large
    have d := Nat.le_mul_of_pos_right b (show z > 0 by omega)
    have hi := sq z z0
    rw [Nat.add_mul] at a
    omega
  exact ⟨Nat.mul_le_mul_right j le,Nat.le_trans le (Nat.le_mul_of_pos_right k hj)⟩

/-- Clear denominators of the competing exponent. The positive gap
between integer coefficients pays the entire remaining encoding cost. -/
theorem self_clock (a d b c z k j : Nat) (lt : a < d)
    (z0 : 4 ≤ z) (large : b+c ≤ z) (hk : 2^z ≤ k) (hj : 1 ≤ j) :
    a*k*j + (b+c*z)*j ≤ d*k*j := by
  have low := (absorption b c z k j z0 large hk hj).1
  have pay := Nat.mul_le_mul_right j (Nat.mul_le_mul_right k lt)
  rw [Nat.succ_mul,Nat.add_mul] at pay
  omega

/-- Pack m data bits and an end marker into j low bits of the length
and floor(A k j / B) payload bits. The leading factor k B / (B + A k)
is strictly below B / A at every finite positive denominator. -/
theorem packing (A B k m : Nat) (pos : 0 < B) :
    let W := B+A*k
    let j := (B*(m+1) + (W-1))/W
    m+1 ≤ j + (A*k*j)/B ∧
    W*(k*j) ≤ k*B*m + k*(B+W) ∧
    A*(k*B) < B*W := by
  let W := B+A*k
  have w : 0 < W := by unfold W; omega
  let M := B*(m+1) + (W-1)
  let j := M/W
  have jhi : W*j ≤ M := Nat.mul_div_le _ _
  have jlo : B*(m+1) ≤ W*j := by
    have d : W*j + M % W = M := Nat.div_add_mod _ _
    have r := Nat.mod_lt M w
    omega
  refine ⟨?_,?_,?_⟩
  · change m+1 ≤ j + A*k*j / B
    have d := Nat.div_add_mod (A*k*j) B
    have r := Nat.mod_lt (A*k*j) pos
    apply Nat.le_of_not_lt
    intro failure
    have tooSmall := Nat.mul_le_mul_left B failure
    rw [Nat.succ_eq_add_one, Nat.mul_succ, Nat.mul_add B j] at tooSmall
    unfold W at jlo
    rw [Nat.add_mul] at jlo
    omega
  · change W*(k*j) ≤ k*B*m + k*(B+W)
    have le := Nat.mul_le_mul_left k (Nat.le_trans jhi
      (show M ≤ B*m + (B + W) by unfold M; rw [Nat.mul_succ]; omega))
    rw [Nat.mul_left_comm W, Nat.mul_assoc k B]
    rw [Nat.mul_add k (B*m)] at le
    exact le
  · rw [← Nat.mul_assoc,Nat.mul_comm (A*k),Nat.mul_add]
    have := Nat.mul_pos pos pos
    omega

end PaddedRates

#print axioms PaddedRates.Delays.each_error
#print axioms PaddedRates.Delays.subexponential
#print axioms PaddedRates.self_clock
#print axioms PaddedRates.packing
