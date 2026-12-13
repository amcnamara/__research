import ShortParityBoundary

/-! Count the translated chains, exclude a full-block collision, and
cancel the choice of a long public representative in the phase test. -/
namespace TranslatedPrismPackets
open ShortParity

variable {n k b : Nat}

def fill (bit : Bool) : Mask k := fun _ => bit

theorem complement (mask : Mask k) :
    weight (sx (fill true) mask) + weight mask = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (tailMask mask)
    change ((if true ^^ mask 0 then 1 else 0) + weight (sx (fill true) (tailMask mask))) +
      ((if mask 0 then 1 else 0) + weight (tailMask mask)) = k+1
    cases mask 0 <;> simp <;> omega

theorem perSlot (mask : Mask k) (value : Bool) (size : weight mask = b)
    (half : 2*b ≤ k) :
    weight (sx (fill value) mask) = b + (if value then 1 else 0)*(k-2*b) := by
  cases value
  · change weight (sx emptyMask mask) = _
    simp [size]
  · have h := complement mask
    simp only [if_true, Nat.one_mul]
    omega

def translated : {n : Nat} → Mask n → (Fin n → Mask k) → Nat
  | 0, _, _ => 0
  | _+1, x, a => weight (sx (fill (x 0)) (a 0)) +
      translated (tailMask x) (fun j => a j.succ)

theorem blocks (x : Mask n) (a : Fin n → Mask k)
    (weights : ∀ i, weight (a i) = b) (half : 2*b ≤ k) :
    translated x a = n*b + weight x*(k-2*b) := by
  induction n with
  | zero => simp [translated, weight]
  | succ n ih =>
    have h := ih (tailMask x) (fun j => a j.succ) (fun j => weights j.succ)
    rw [translated, perSlot (a 0) (x 0) (weights 0) half, h, weight,
        Nat.succ_mul n b, Nat.add_mul _ (weight (tailMask x))]
    omega

theorem simultaneous (x : Mask n) (a : Fin n → Mask k)
    (weights : ∀ i, weight (a i) = b) (half : 2*b ≤ k)
    (room : 8 * weight x ≤ n) :
    8 * translated x a ≤ n*k + 6*(n*b) := by
  have h := Nat.mul_le_mul_right (k-2*b) room
  rw [Nat.mul_assoc, Nat.mul_sub n k (2*b), Nat.mul_comm 2 b, ← Nat.mul_assoc n b] at h
  have h2 := Nat.mul_le_mul_left n half
  rw [Nat.mul_comm 2 b, ← Nat.mul_assoc n b] at h2
  rw [blocks x a weights half, Nat.mul_comm 2 b]
  omega

theorem noAlias (a c : Mask k) (small : weight a + weight c < k) :
    sx a c ≠ fill true := by
  intro bad
  have h := weight_sx a c
  rw [bad] at h
  have t := complement (emptyMask : Mask k)
  rw [sx_empty, weight_empty] at t
  omega

theorem dot_comm (a c : Mask n) : dot a c = dot c a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, ih (tailMask a) (tailMask c), Bool.and_comm]

def disclosed (base : Mask n) (p : Fin n) (h : Bool) : Mask n :=
  if h then sx (unitMask p) base else base

theorem fileBit (a base : Mask n) (p : Fin n) (h : Bool) :
    dot a (disclosed base p h) = ((h && a p) ^^ dot a base) := by
  cases h
  · simp [disclosed]
  · simp only [disclosed, if_true, Bool.true_and]
    rw [dot_comm, dot_sx, dot_unit, dot_comm base a]

/-- z and e need agree on the seed character only. Their marked bits
may be opposite. The same translation a is used at the two calls. -/
theorem relativeSign (a e z base : Mask n) (p : Fin n) (h : Bool)
    (same : dot z base = dot e base) :
    let w := disclosed base p h
    (dot a w ^^ dot (sx a e) w ^^ dot z w ^^ (h && z p)) = (h && e p) := by
  dsimp only
  rw [dot_sx, fileBit, fileBit, fileBit, same]
  cases h <;> cases a p <;> cases e p <;> cases z p <;>
    cases dot a base <;> cases dot e base <;> rfl

#print axioms perSlot
#print axioms blocks
#print axioms simultaneous
#print axioms noAlias
#print axioms relativeSign
end TranslatedPrismPackets
