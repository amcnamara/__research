import Mathlib

namespace ProductsOnASuccessfulPadFiber
open Finset

def compress : Bool × Bool → Fin 3
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (true,true) => 0

lemma compressed {x y : Bool × Bool} (hx : x ≠ (true,true)) (hy : y ≠ (true,true))
    (he : compress x = compress y) : x = y := by
  revert x y
  decide

/-- Index the retained squarefree monomials by X. Record first their s
matched disjoint pairs, then the k unused sites. A discarded quadratic
leading monomial rules out the joint 11 pattern on its pair. -/
theorem density {X : Type} [Fintype X] {s k : ℕ}
    (pair : X → Fin s → Bool × Bool) (rest : X → Fin k → Bool)
    (free : ∀ x i, pair x i ≠ (true,true))
    (sep : ∀ x y, pair x = pair y → rest x = rest y → x = y) :
    Fintype.card X * 4^s ≤ 2^(2*s+k) * 3^s := by
  let enc : X → (Fin s → Fin 3) × (Fin k → Bool) :=
    fun x => (fun i => compress (pair x i), rest x)
  have inj : Function.Injective enc := by
    intro x y h
    refine sep x y (funext fun i => ?_) (congrArg Prod.snd h)
    exact compressed (free x i) (free y i) (congrArg (fun f => f.1 i) h)
  have bound : Fintype.card X ≤ 3^s * 2^k := by
    simpa using Fintype.card_le_of_injective enc inj
  calc
    _ ≤ 3^s * 2^k * 4^s := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [pow_add, pow_mul]; ring

/-- If both inputs of an affine output use the same linear block, a
fixed difference sends them to a constant. Using both genuine constants
pays one unit and a square when their difference was not the given one. -/
theorem missing (X : Type) [DecidableEq X] (a b c d : X)
    (hc : c ≠ d) (h1 : ¬(a = c ∧ b = d)) (h2 : ¬(a = d ∧ b = c)) :
    let e : ℝ := if c = a ∨ c = b then 0 else 1
    let f : ℝ := if d = a ∨ d = b then 0 else 1
    (-1 : ℝ) = -e - f + (e*f)^2 := by
  dsimp
  split_ifs with hx hy
  · exfalso
    rcases hx with h|h <;> rcases hy with k|k
    · exact hc (h.trans k.symm)
    · exact h1 ⟨h.symm,k.symm⟩
    · exact h2 ⟨k.symm,h.symm⟩
    · exact hc (h.trans k.symm)
  all_goals norm_num

/-- Universal hashing of signed weights on distinct old words. -/
theorem hashVariance {W : Type} [Fintype W] [DecidableEq W]
    {Q : Type} [Fintype Q] (w : W → ℝ) (p : Q → ℝ) (t : ℝ)
    (hit : Q → W → ℝ) (m : ∑ i, w i = 1)
    (pair : ∀ i j, ∑ q, p q * ((t*hit q i-1)*(t*hit q j-1)) =
        if i = j then t-1 else 0) :
    ∑ q, p q * (t * (∑ i, w i * hit q i) - 1)^2 =
      (t-1) * ∑ i, w i^2 := by
  have h (q) : t * (∑ i, w i * hit q i) - 1 =
      ∑ i, w i * (t*hit q i - 1) := by
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, m, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [h, sq, sum_mul, mul_sum]
  rw [sum_comm]
  have h2 (i j) : ∑ q, p q * (w i * (t * hit q i - 1) * (w j * (t * hit q j - 1))) =
      w i * w j * (if i = j then t-1 else 0) := by
    rw [← pair, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [h2, mul_ite, mul_zero]
  simp
  ring

#print axioms density
#print axioms missing
#print axioms hashVariance
end ProductsOnASuccessfulPadFiber
