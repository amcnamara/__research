import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-
The rank-q table uses one common moment per parity, including a mask
shared by two differently based spans. The weights below have already
been scaled by a common power of three. They are allowed to be signed.
-/
namespace ParityIntegralSupport

open Finset
variable {I X P J U : Type*}

def part (A : Finset I) (b : I → ℤ) : ℤ := ∏ i ∈ A, 2 * (-b i)

def short (q : ℕ) (A : Finset I) (b : I → ℤ) : ℤ :=
  ∑ t ∈ A.powerset.filter (fun t => t.card < q), part t b

theorem tail_dvd (q : ℕ) (A : Finset I) (b : I → ℤ) :
    (2 : ℤ) ^ q ∣ (∏ i ∈ A, (1 + 2 * (-b i))) - short q A b := by
  have split := sum_filter_add_sum_filter_not A.powerset
    (fun t => t.card < q) (fun t => part t b)
  rw [prod_one_add]
  change (2 : ℤ) ^ q ∣ (∑ t ∈ A.powerset, part t b) - _
  rw [← split, short, add_sub_cancel_left]
  refine dvd_sum fun t ht => ?_
  rw [part, prod_mul_distrib, prod_const]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt (mem_filter.mp ht).2)) _

/-- Orthogonality at one table, without assuming that the input
assignment is admissible. -/
theorem mass_dvd [AddGroup P] [Fintype P] (f : P → ℤ)
    (mult : ∀ a b, f (a+b) = f a * f b) :
    (Fintype.card P : ℤ) ∣ ∑ p, f p := by
  by_cases trivial : ∀ p, f p = 1
  · simp [trivial]
  obtain ⟨a, ha⟩ := not_forall.mp trivial
  have h : (f a - 1) * (∑ p, f p) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
    simpa only [Equiv.coe_addLeft, mult] using Equiv.sum_comp (Equiv.addLeft a) f
  rw [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha)]
  exact dvd_zero _

variable [Fintype X]

def moment (q : ℕ) (W : X → ℤ) (c : P → J) (A : J → Finset I)
    (b : J → X → I → ℤ) (r : J → X → ℤ) (s : P → X → ℤ) (p : P) : ℤ :=
  ∑ x, W x * (short q (A (c p)) (b (c p) x) * (r (c p) x * s p x))

/-- A class shares one truncated reference even when its support is
dense. At every mask this agrees with the true coin-zero moment modulo
the largest packet size. -/
theorem one_mask (q : ℕ) (W : X → ℤ) (c : P → J) (A : J → Finset I)
    (b : J → X → I → ℤ) (r : J → X → ℤ) (s : P → X → ℤ)
    (expand : ∀ j x, r j x = ∏ i ∈ A j, (1 + 2 * (-b j x i)))
    (unit : ∀ j x, r j x * r j x = 1) (p : P) :
    (2 : ℤ)^q ∣ (∑ x, W x * s p x) - moment q W c A b r s p := by
  rw [moment, ← sum_sub_distrib]
  refine dvd_sum fun x _ => ?_
  have h := tail_dvd q (A (c p)) (b (c p) x)
  rw [← expand] at h
  have identity : s p x = r (c p) x * (r (c p) x * s p x) := by
    rw [← mul_assoc, unit, one_mul]
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  have eq := congrArg (fun t => t - short q (A (c p)) (b (c p) x) *
    (r (c p) x * s p x)) identity
  dsimp only at eq
  rw [eq, ← sub_mul]
  exact dvd_mul_of_dvd_left h _

/-- Integer inversion on one measured span. The same function "moment"
may be restricted to every other span. -/
theorem integral [AddCommGroup P] [Fintype P] (q : ℕ)
    (size : (Fintype.card P : ℤ) ∣ (2 : ℤ)^q)
    (W : X → ℤ) (c : P → J) (A : J → Finset I)
    (b : J → X → I → ℤ) (r : J → X → ℤ) (s : P → X → ℤ)
    (expand : ∀ j x, r j x = ∏ i ∈ A j, (1 + 2 * (-b j x i)))
    (unit : ∀ j x, r j x * r j x = 1)
    (charS : ∀ x p t, s (p+t) x = s p x * s t x)
    (β : P → ℤ) (charB : ∀ p t, β (p+t) = β p * β t) :
    (Fintype.card P : ℤ) ∣ ∑ p, β p * moment q W c A b r s p := by
  have orig : (Fintype.card P : ℤ) ∣ ∑ p, β p * (∑ x, W x * s p x) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine dvd_sum fun x _ => ?_
    have h := mass_dvd (fun p => β p * s p x) (by
      intro a d
      dsimp only
      rw [charS, charB]
      ring)
    simp_rw [show ∀ p, β p * (W x * s p x) = W x * (β p * s p x) by
      intro p; ring]
    rw [← mul_sum]
    exact dvd_mul_of_dvd_right h _
  have err : (Fintype.card P : ℤ) ∣ (∑ p, β p * (∑ x, W x * s p x)) -
      ∑ p, β p * moment q W c A b r s p := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun p _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (size.trans (one_mask q W c A b r s expand unit p)) _
  simpa only [sub_sub_cancel] using dvd_sub orig err

/-- At a forbidden entry every admissible local pattern has a mask
which gives an opposite sign to the requested one. Adding that mask
pairs the terms of any fixed coin class. -/
theorem cancelled [AddCommGroup P] [Fintype P] [DecidableEq J]
    (c : P → J) (j : J) (s β : P → ℤ)
    (charS : ∀ p t, s (p+t) = s p * s t)
    (charB : ∀ p t, β (p+t) = β p * β t)
    (v : P) (ker : ∀ p, c (p+v) = c p) (opp : β v * s v = -1) :
    (∑ p ∈ univ.filter (fun p => c p = j), β p * s p) = 0 := by
  let G (p : P) := if c p = j then β p * s p else (0 : ℤ)
  have neg : ∀ p, G (p + v) = -G p := by
    intro p
    unfold G
    rw [ker, charS, charB, mul_mul_mul_comm, opp]
    split <;> ring
  have h := Equiv.sum_comp (Equiv.addRight v) G
  simp only [Equiv.coe_addRight, neg, sum_neg_distrib] at h
  rw [sum_filter]
  change (∑ p, G p) = 0
  omega

/-- The signed global extension W need only agree, term by term, with
local laws. Each truncated product and coin class may use a different
local law. All members of that class use the same one. -/
theorem support [AddCommGroup P] [Fintype P] [Fintype J] [DecidableEq J]
    (q : ℕ) (W : X → ℤ) (c : P → J) (A : J → Finset I)
    (b : J → X → I → ℤ) (r : J → X → ℤ) (s : P → X → ℤ)
    (charS : ∀ x p t, s (p+t) x = s p x * s t x)
    (β : P → ℤ) (charB : ∀ p t, β (p+t) = β p * β t)
    (extend : ∀ j t, t ∈ (A j).powerset → t.card < q →
      ∃ L : X → ℤ,
        (∀ p, c p = j →
          (∑ x, W x * (part t (b j x) * (r j x * s p x))) =
          ∑ x, L x * (part t (b j x) * (r j x * s p x))) ∧
        ∀ x, L x ≠ 0 → ∃ v, (∀ p, c (p+v) = c p) ∧ β v * s v x = -1) :
    (∑ p, β p * moment q W c A b r s p) = 0 := by
  rw [← sum_fiberwise univ c]
  apply sum_eq_zero
  intro j _
  let terms := (A j).powerset.filter (fun t => t.card < q)
  let G (p : P) (t : Finset I) (x : X) :=
    part t (b j x) * (r j x * s p x)
  have h : ∀ p ∈ univ.filter (fun p => c p = j),
      β p * moment q W c A b r s p =
        ∑ t ∈ terms, β p * (∑ x, W x * G p t x) := by
    intro p hp
    rw [moment, (mem_filter.mp hp).2]
    simp only [short, terms, G, sum_mul, mul_sum]
    rw [sum_comm]
  rw [sum_congr rfl h, sum_comm]
  apply sum_eq_zero
  intro t ht
  obtain ⟨L, same, miss⟩ := extend j t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  calc
    _ = ∑ p ∈ univ.filter (fun p => c p = j),
          β p * (∑ x, L x * G p t x) := by
      refine sum_congr rfl fun p hp => ?_
      exact congrArg (β p * ·) (same p (mem_filter.mp hp).2)
    _ = 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro x _
      by_cases vanish : L x = 0
      · simp [vanish]
      obtain ⟨v, ker, opp⟩ := miss x vanish
      have hz := cancelled c j (fun p => s p x) β (charS x) charB v ker opp
      have eq : ∀ p, β p * (L x * G p t x) =
          (L x * part t (b j x) * r j x) * (β p * s p x) := by
        intro p
        unfold G
        ring
      simp_rw [eq]
      rw [← mul_sum, hz, mul_zero]

/-- Orthogonal inversion returns a full integral table with the
prescribed (scaled) moments, on every mask, and the required zeros. -/
theorem table [Fintype P] [Fintype U] [DecidableEq P] [Nonempty P]
    (β : U → P → ℤ) (M : P → ℤ)
    (ortho : ∀ p t, (∑ u, β u p * β u t) =
      if p = t then (Fintype.card P : ℤ) else 0)
    (divides : ∀ u, (Fintype.card P : ℤ) ∣ ∑ p, β u p * M p) :
    ∃ w : U → ℤ, (∀ p, (∑ u, β u p * w u) = M p) ∧
      ∀ u, (∑ p, β u p * M p) = 0 → w u = 0 := by
  choose w hw using divides
  have ne : (Fintype.card P : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨w, ?_, fun u hu => (mul_eq_zero.mp ((hw u).symm.trans hu)).resolve_left ne⟩
  intro p
  apply mul_left_cancel₀ ne
  calc
    _ = ∑ u, β u p * (∑ t, β u t * M t) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [hw u, mul_left_comm]
    _ = ∑ t, (∑ u, β u p * β u t) * M t := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by
      simp [ortho, ite_mul]

/-- The same two coefficients work for all the overlaps of all
tables after the two respective common denominators are cleared. -/
theorem masses (a b : ℕ) :
    ∃ i j : ℤ, (2 : ℤ)^a * i + (3 : ℤ)^b * j = 1 := by
  have h := Nat.gcd_eq_gcd_ab (2^a) (3^b)
  have hi : Nat.gcd (2^a) (3^b) = 1 :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  rw [hi] at h
  refine ⟨Nat.gcdA (2^a) (3^b), Nat.gcdB (2^a) (3^b), ?_⟩
  simpa using h.symm

#print axioms integral
#print axioms support
#print axioms table
#print axioms masses
end ParityIntegralSupport
