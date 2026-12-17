import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
Precision after a Boolean multiplier. If a sparse sum of characters vanishes
at all shifts, each of its coefficients loses at most the logarithm of the
number of characters. This price is paid from the shifted equations afresh.
-/

namespace RestoringPrecisionOnTheMeasuredLetters

open Finset
variable {I G : Type} [Fintype G] [AddGroup G]
variable (c : I → G → ℤ)

def keep (s : Finset I) (x : G) := s.filter fun i => c i x = 1

theorem balanced (f : G → ℤ) (h : ∀ x y, f (x+y) = f x * f y)
    (nontrivial : ∃ x, f x ≠ 1) : ∑ x, f x = 0 := by
  obtain ⟨x, hx⟩ := nontrivial
  have e : (f x-1) * (∑ y, f y) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
    simpa only [Equiv.coe_addLeft, h] using Equiv.sum_comp (Equiv.addLeft x) f
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hx)

theorem halve (s : Finset I) (sign : ∀ i ∈ s, ∀ x, c i x = 1 ∨ c i x = -1)
    (zero : ∀ i ∈ s, (∑ x, c i x) = 0) :
    ∃ x, 2 * (keep c s x).card ≤ s.card := by
  have count (x : G) :
      (2 : ℤ) * (keep c s x).card - (s.card : ℤ) = ∑ i ∈ s, c i x := by
    rw [show ((keep c s x).card : ℤ) = ∑ i ∈ keep c s x, (1 : ℤ) by simp,
      keep, sum_filter, mul_sum,
      show (s.card : ℤ) = ∑ _ ∈ s, (1 : ℤ) by simp, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rcases sign i hi x with h|h <;> simp [h]
  by_contra! bad
  have pos : (0 : ℤ) < ∑ x, ∑ i ∈ s, c i x := by
    apply sum_pos
    · intro x _
      rw [← count]
      have := bad x
      omega
    · exact univ_nonempty
  rw [sum_comm, sum_eq_zero (fun i hi => zero i hi)] at pos
  exact (lt_irrefl 0) pos

theorem isolate (r : ℕ) (s : Finset I) (a : I → ℤ) (v M : ℤ)
    (small : s.card < 2^r)
    (sign : ∀ i ∈ s, ∀ x, c i x = 1 ∨ c i x = -1)
    (mul : ∀ i ∈ s, ∀ x y, c i (x+y) = c i x * c i y)
    (nt : ∀ i ∈ s, ∃ x, c i x ≠ 1)
    (observed : ∀ x, M ∣ v + ∑ i ∈ s, c i x * a i) :
    M ∣ (2 : ℤ)^r * v := by
  induction r generalizing s a v with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, card_eq_zero] at small
    simpa [small] using observed 0
  | succ r ih =>
    obtain ⟨u, good⟩ := halve c s sign (fun i hi => balanced (c i) (mul i hi) (nt i hi))
    have sub : keep c s u ⊆ s := filter_subset _ _
    rw [pow_succ] at small
    have rem : (keep c s u).card < 2^r := by omega
    rw [pow_succ, mul_assoc]
    refine ih (keep c s u) (fun i => 2*a i) (2*v) rem
      (fun i hi => sign i (sub hi)) (fun i hi => mul i (sub hi))
      (fun i hi => nt i (sub hi)) ?_
    intro x
    convert dvd_add (observed x) (observed (u+x)) using 1
    simp only [keep, sum_filter, add_add_add_comm v _ v, ← sum_add_distrib, two_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mul i hi]
    rcases sign i hi u with h|h <;> simp [h,mul_add]

/-- Include the target as a separate constant after twisting the characters.
    Errors in the represented weights need only be multiples of M
    after multiplication by the provisional coefficients. -/
theorem restore (r : ℕ) (s : Finset I) (a : I → ℤ) (v M : ℤ)
    (small : s.card < 2^r)
    (sign : ∀ i ∈ s, ∀ x, c i x = 1 ∨ c i x = -1)
    (mul : ∀ i ∈ s, ∀ x y, c i (x+y) = c i x * c i y)
    (nt : ∀ i ∈ s, ∃ x, c i x ≠ 1)
    (W : G → ℤ) (w : I → G → ℤ)
    (m : ∀ x, M ∣ W x + ∑ i ∈ s, w i x)
    (err : ∀ x, M ∣ W x - v)
    (errors : ∀ i ∈ s, ∀ x, M ∣ w i x - c i x * a i) :
    M ∣ (2 : ℤ)^r * v := by
  apply isolate c r s a v M small sign mul nt
  intro x
  have e := dvd_add (err x) (dvd_sum fun i hi => errors i hi x)
  rw [sum_sub_distrib, sub_add_sub_comm] at e
  simpa only [sub_sub_cancel] using dvd_sub (m x) e

theorem provisional (k M a b y g : ℤ) (h : M ∣ k*a) (h' : M ∣ k*b)
    (shift : 2*y = a-g*b) : M ∣ (2*k)*y := by
  convert dvd_sub h (dvd_mul_of_dvd_right h' g) using 1
  rw [mul_comm 2 k, mul_assoc, shift]; ring

theorem payError (k M a c : ℤ) (h : M ∣ k*a) (h' : k ∣ c) : M ∣ c*a :=
  h.trans (mul_dvd_mul_right h' _)

theorem preserve (M x y b : ℤ) (w : M ∣ x)
    (transfer : 2*M ∣ 2*y - (2*b)*x) : M ∣ y := by
  have d := dvd_mul_of_dvd_right w b
  have h := dvd_add transfer (show 2*M ∣ (2*b)*x by
    rw [mul_assoc]; exact mul_dvd_mul_left 2 d)
  rw [sub_add_cancel] at h
  exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h

theorem undoSign (q M c h : ℤ) (base : M ∣ q*c) (inv : q ∣ h*h-1)
    (read : M ∣ h*c) : M ∣ c := by
  have d := dvd_sub (dvd_mul_of_dvd_right read h) (payError _ _ _ _ base inv)
  rw [← mul_assoc, ← sub_mul] at d
  simpa using d

/-- A truncated sign acts as the identity modulo two. Its multiplication
    operator need not have a small inverse over the integers. -/
theorem oddFilter {A : Type} (op : (A → ℤ) →+ (A → ℤ))
    (odd : ∀ z i, (2 : ℤ) ∣ op z i - z i)
    (k : ℕ) (v : A → ℤ) (h : ∀ i, (2 : ℤ)^k ∣ op v i) :
    ∀ i, (2 : ℤ)^k ∣ v i := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have even (i : A) : (2 : ℤ) ∣ v i := by
      have hh := h i
      rw [pow_succ] at hh
      have hv := (dvd_mul_left (2 : ℤ) ((2 : ℤ)^k)).trans hh
      simpa only [sub_sub_cancel] using dvd_sub hv (odd v i)
    choose u hu using even
    have eq : v = u + u := by ext i; simp [hu i,two_mul]
    have step (i : A) : (2 : ℤ)^k ∣ op u i := by
      have hh := h i
      rw [eq, map_add, Pi.add_apply, ← two_mul, pow_succ'] at hh
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hh
    intro i
    rw [hu, pow_succ']
    exact mul_dvd_mul_left _ (ih u step i)

#print axioms oddFilter
#print axioms restore
#print axioms provisional
#print axioms preserve
#print axioms undoSign
#print axioms balanced
#print axioms halve
#print axioms isolate
end RestoringPrecisionOnTheMeasuredLetters
