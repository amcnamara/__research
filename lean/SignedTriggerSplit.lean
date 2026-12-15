import Mathlib

/-! A branch in the coherent first-success sampler. Each entry records the
absence probability and the observed flag. No normalization is assumed. -/
namespace SignedTriggerSplit

structure Branch where
  q : ℚ
  pos : 0 < q
  lt : q < 1
  bit : Bool

def emptyMass : List Branch → ℚ
  | [] => 1
  | b :: l => b.q * emptyMass l

def mass : List Branch → ℚ
  | [] => 1
  | b :: l => (if b.bit then 1-b.q else b.q) * mass l

def fired : List Branch → Bool
  | [] => false
  | b :: l => b.bit || fired l

def needHit : List Branch → ℚ
  | [] => 0
  | b :: l =>
    if b.bit then (1-b.q)/(1-b.q*emptyMass l) * mass l
    else (b.q*(1-emptyMass l))/(1-b.q*emptyMass l) * needHit l

theorem empty_bounds (l : List Branch) : 0 < emptyMass l ∧ emptyMass l ≤ 1 := by
  induction l with
  | nil => simp [emptyMass]
  | cons b l ih =>
    rw [emptyMass]
    exact ⟨mul_pos b.pos ih.1,
      (mul_le_of_le_one_right b.pos.le ih.2).trans b.lt.le⟩

theorem conditional (l : List Branch) :
    (1-emptyMass l) * needHit l = if fired l then mass l else 0 := by
  induction l with
  | nil => simp [emptyMass, fired]
  | cons b l ih =>
    have ht : b.q * emptyMass l < 1 :=
      (mul_le_of_le_one_right b.pos.le (empty_bounds l).2).trans_lt b.lt
    have hn : 1-b.q*emptyMass l ≠ 0 := (sub_pos.mpr ht).ne'
    cases h : b.bit with
    | true =>
      simp only [needHit, mass, emptyMass, fired, h, Bool.true_or, if_true]
      rw [← mul_assoc, mul_div_cancel₀ _ hn]
    | false =>
      simp only [needHit, mass, emptyMass, fired, h, Bool.false_or, Bool.false_eq_true, if_false]
      rw [← mul_assoc, mul_div_cancel₀ _ hn, mul_assoc, ih]
      split <;> simp

theorem zero (l : List Branch) (h : fired l = false) : emptyMass l = mass l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [fired, Bool.or_eq_false_iff] at h
    simp [emptyMass, mass, h.1, ih h.2]

theorem restore (l : List Branch) :
    (if fired l then 1-emptyMass l else emptyMass l) *
    (if fired l then needHit l else 1) = mass l := by
  cases h : fired l with
  | true => simpa [h] using conditional l
  | false => simpa [h] using zero l h

#print axioms empty_bounds
#print axioms conditional
#print axioms zero
#print axioms restore
end SignedTriggerSplit
