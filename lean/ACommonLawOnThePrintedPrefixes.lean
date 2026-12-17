import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two tables of opposite parity have identical deletions. Work with
integer numerators, so there is no division by a mass or by two.
-/

namespace ACommonLawOnThePrintedPrefixes
variable {I : Type} [DecidableEq I]
abbrev Bits (I : Type) := I → Bool

def toggle (i : I) (x : Bits I) : Bits I :=
  Function.update x i (!x i)

theorem constant_of_toggle [Fintype I] (p : Bits I → ℤ)
    (inv : ∀ i x, p x = p (toggle i x)) (x y : Bits I) : p x = p y := by
  have aux : ∀ s : Finset I, ∀ x : Bits I, (∀ i ∉ s, x i = y i) → p x = p y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w h
      congr 1
      exact funext fun i => h i (by simp)
    | @insert i s hi ih =>
      intro w h
      by_cases hwi : w i = y i
      · apply ih w
        intro j hj
        by_cases e : j = i
        · exact e.symm ▸ hwi
        exact h j (by simp [e,hj])
      rw [inv i w]
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        simp [toggle]
        cases h1 : w i <;> cases h2 : y i <;> simp_all
      simpa [toggle,e] using h j (by simp [e,hj])
  exact aux Finset.univ x (by simp)

theorem forced {h : ℕ}
    (p q : Bits (Fin (h+1)) → ℤ) (code : Bits (Fin (h+1)) → Bool)
    (opp : ∀ i x, code (toggle i x) = (!code x))
    (onP : ∀ x, code x = true → p x = 0) (onQ : ∀ x, code x = false → q x = 0)
    (agree : ∀ i x, p x + p (toggle i x) = q x + q (toggle i x))
    (m : ℤ) (hp : ∑ x, p x = m) (hq : ∑ x, q x = m) :
    (∀ y, (2:ℤ)^h * (p y + q y) = m) ∧ (2:ℤ)^h ∣ m := by
  have hflip : ∀ i x, (p x + q x) = (p (toggle i x) + q (toggle i x)) := by
    intro i x
    have a := agree i x
    cases hc : code x
    · rw [onQ x hc, onP (toggle i x) (by simp [opp,hc])] at a ⊢
      omega
    · rw [onP x hc, onQ (toggle i x) (by simp [opp,hc])] at a ⊢
      omega
  have mass (y : Bits (Fin (h+1))) : (2:ℤ)^h * (p y + q y) = m := by
    have hsum : (∑ x, (p x + q x)) = ∑ _ : Bits (Fin (h+1)), (p y + q y) :=
      Finset.sum_congr rfl fun x _ => constant_of_toggle _ hflip x y
    rw [Finset.sum_add_distrib, hp,hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat,pow_succ] at hsum
    linarith
  exact ⟨mass,_, (mass (fun _ => false)).symm⟩


omit [DecidableEq I] in
/-- Given a common numerator on a restricted family of events,
construct integral affine combinations with the same residues there. -/
theorem lift {h : ℕ} (M : ℤ) (odd : ∃ k : ℤ, M = 2*k+1)
    {Z E : Type} [Fintype I] (count : Fintype.card I = 2^h)
    (a : Z → E → ℤ) (t : Z → I → E → ℤ)
    (same : ∀ z z' e, ∑ i, t z i e = ∑ i, t z' i e) :
    ∃ b c : ℤ, b + c * Fintype.card I = 1 ∧
      ∀ z z' e, M ∣ (b*a z e + c*∑ i, t z i e) -
                    (b*a z' e + c*∑ i, t z' i e) := by
  obtain ⟨k,hk⟩ := odd
  have prime : IsCoprime (2:ℤ) M := ⟨-k,1,by rw [hk]; ring⟩
  have aux : IsCoprime ((2:ℤ)^h) M := prime.pow_left
  obtain ⟨c,v,hv⟩ := aux
  refine ⟨v*M,c,?_,fun z z' e => ?_⟩
  · rw [count,Nat.cast_pow,Nat.cast_ofNat,add_comm]
    exact hv
  · rw [same z z' e]
    exact ⟨v*(a z e-a z' e),by ring⟩

#print axioms constant_of_toggle
#print axioms forced
#print axioms lift
end ACommonLawOnThePrintedPrefixes
