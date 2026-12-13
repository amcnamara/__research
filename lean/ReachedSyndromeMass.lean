import ShortParityBoundary
import PrismSyndromeAnchorFilter

/-! A regular phase estimate uses majority on each translated chain.
The counting argument relates short representatives to distinct syndromes,
charging unknown auxiliary degrees of freedom only in the denominator. -/
namespace ReachedSyndromeMass
open ShortParity PrismSyndromeAnchorFilter

variable {k B : Nat}

def repeated (b : Bool) : Mask k := fun _ => b
def majority (w : Mask k) : Bool := decide (k < 2 * weight w)

theorem ones (k : Nat) : weight (repeated true : Mask k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 1 + weight (repeated true : Mask k) = k + 1
    omega

theorem wrongVote (x : Bool) (e : Mask k)
    (wrong : majority (sx (repeated x) e) ≠ x) : k ≤ 2 * weight e := by
  cases x with
  | false =>
    change majority (sx emptyMask e) ≠ false at wrong
    simp [majority] at wrong
    omega
  | true =>
    have h := weight_sx (sx (repeated true) e) e
    rw [sx_twice, ones] at h
    simp only [majority, ne_eq, decide_eq_true_eq] at wrong
    omega

theorem strictFlip (x : Bool) (e : Mask k)
    (many : k < 2 * weight e) : majority (sx (repeated x) e) ≠ x := by
  have both : weight (sx (repeated true) e) + weight e = k := by
    clear many
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := ih (tailMask e)
      change ((if true ^^ e 0 then 1 else 0) + weight (sx (repeated true) (tailMask e))) +
        ((if e 0 then 1 else 0) + weight (tailMask e)) = k+1
      cases e 0 <;> simp <;> omega
  cases x with
  | false =>
    change majority (sx emptyMask e) ≠ false
    simp [majority, many]
  | true =>
    simp [majority]
    omega

/-- A corruption of exactly ceil(B/18) votes is too far from all words,
given the lower bound 119/1000 on the ambient relative distance. -/
theorem forcedDecline (votes x y : Mask B) (size : B = 64 ∨ 128 ≤ B)
    (r : weight (sx votes x) = (B+17)/18)
    (separated : y = x ∨ 119*B ≤ 1000*weight (sx x y)) :
    B ≤ 18 * weight (sx votes y) := by
  rcases separated with h | h
  · rw [h, r]; omega
  · have tri := weight_sx (sx x votes) (sx votes y)
    rw [sx_join, sx_comm x votes] at tri
    rcases size with eq | large
    · subst B; omega
    · omega

variable {A S : Type}

theorem hit (xs : List A) (f : A → Nat) (h : ∀ x ∈ xs, 1 ≤ f x) :
    xs.length ≤ total xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Every source item has an incident target, each target sees at most J sources. -/
theorem charge (xs : List A) (ss : List S) (f : A → S → Bool) (J : Nat)
    (h : ∀ a ∈ xs, 1 ≤ (ss.filter (f a)).length)
    (j : ∀ s ∈ ss, (xs.filter (fun a => f a s)).length ≤ J) :
    xs.length ≤ ss.length*J := by
  have lo := hit xs (fun a => (ss.filter (f a)).length) h
  rw [swap] at lo
  exact Nat.le_trans lo (bound ss _ J j)

/-- xs is the reduced ball and ss is the list of reached syndromes.
bad and spoiled are the corresponding subsets. -/
theorem distortion (xs spoiled : List A) (ss bad : List S)
    (f : A → S → Bool) (J : Nat)
    (h : ∀ a ∈ xs, 1 ≤ (ss.filter (f a)).length)
    (j : ∀ s ∈ ss, (xs.filter (fun a => f a s)).length ≤ J)
    (hits : ∀ s ∈ bad, 1 ≤ (spoiled.filter (fun a => f a s)).length)
    (unique : ∀ a ∈ spoiled, (bad.filter (f a)).length ≤ 1) :
    bad.length * xs.length ≤ spoiled.length * (ss.length * J) := by
  have lo := charge xs ss f J h j
  have hi := charge bad spoiled (fun s a => f a s) 1 hits unique
  rw [Nat.mul_one] at hi
  exact Nat.mul_le_mul hi lo

#print axioms wrongVote
#print axioms strictFlip
#print axioms forcedDecline
#print axioms charge
#print axioms distortion
end ReachedSyndromeMass
