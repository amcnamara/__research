import ExtractVerified
import ExtractTail

/-! State the final public guarantee using an eventual probability of
returning the right bit and a sum of conditional survival probabilities.
Separate positive polynomial bounds may be supplied for the reciprocal
correlation and for the mean clock. Neither is queried at run time. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}

namespace Circuit
variable {v m : ℕ}

variable {R : Reader Query} {E : Tag} {c e : ℕ}

theorem mass_pos (E : Tag) {n : ℕ} (hn : 3 ≤ n)
    (F : Form (Fin n)) (h : (solutions F).Nonempty) :
    0 < mass (E.label n) (bucket (q := q n) (solutions F)) := by
  have hq : 8 ≤ q n := by
    have h₀ : 3 ≤ Nat.clog 2 (n+2) := by
      by_contra! hh
      have hlow := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mpr
        (show Nat.clog 2 (n+2) ≤ 2 by omega)
      omega
    exact Nat.pow_le_pow_right (by decide : 0<2) h₀
  have ht := mass_floor (E.label n) (solutions F) h
    (by rw [Fintype.card_fin]; exact ceil_le _) hq
  exact lt_of_lt_of_le (by have := q_pos n; positivity) ht

/-- On the forced histories only, the success probability by time t
converges to at least (1+1/D)/2 and the full expected time is at most B.
The source can be adversarial at each length. -/
def Ordinary (R : Reader Query) (E : Tag) (c : ℕ) (D B : ℕ → ℕ) : Prop :=
  ∀ n, 3 ≤ n → c ≤ n → ∀ F : Form (Fin n), Ordered F →
    (solutions F).Nonempty →
    R.Conditional (question F) (E.label n) (bucket (solutions F)) (1/(D n : ℝ)) (B n)

theorem standard_iff : Ordinary R E c (price e) (price e) ↔ Bias R E c e := by
  unfold Ordinary Bias
  apply forall_congr'
  intro n
  constructor
  · intro h hn hc F hf hx
    exact (R.conditional_iff _ _ _ (mass_pos E hn F hx) _ _).mp (h hn hc F hf hx)
  · intro h hn hc F hf hx
    exact (R.conditional_iff _ _ _ (mass_pos E hn F hx) _ _).mpr (h hn hc F hf hx)

theorem joint_bound {D B : ℕ → ℕ} (hd : Poly D) (hb : Poly B) :
    ∃ e, ∀ n, D n ≤ price e n ∧ B n ≤ price e n := by
  obtain ⟨e,h⟩ := hd.add hb
  exact ⟨e,fun n => ⟨(Nat.le_add_right _ _).trans (h n),(Nat.le_add_left _ _).trans (h n)⟩⟩

theorem subsume {D B : ℕ → ℕ} (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n)
    (h : ∀ n, D n ≤ price e n ∧ B n ≤ price e n)
    (hr : Ordinary R E c D B) : Bias R E c e := by
  apply standard_iff.mp
  intro n hn hc F hf hx
  obtain ⟨hm,⟨a,ha,hta⟩,⟨b,hb,htb⟩⟩ := hr n hn hc F hf hx
  have hlow := one_div_le_one_div_of_le
    (by exact_mod_cast hp n hn hc : 0 < (D n : ℝ))
    (by exact_mod_cast (h n).1 : (D n : ℝ) ≤ price e n)
  exact ⟨hm,⟨a,le_trans (by linarith) ha,hta⟩,⟨b,hb.trans (by exact_mod_cast (h n).2),htb⟩⟩

/-- Actual inputs are the compact proper source and the two pin lists.
The same code works for every completion of the nonlinear tag coordinates.
Safety and the clock hold even if every answer is adversarial. -/
theorem verifiedSearch (C : Machine.Code) (c : ℕ) (D B : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Poly D) (hb : Poly B) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ E : Tag, Ordinary (Print.reader C) E c D B → Complete T := by
  obtain ⟨e,h⟩ := joint_bound hd hb
  obtain ⟨T,d,ht,hs,hc⟩ := printedSearch C c e
  exact ⟨T,d,ht,hs,fun E hr => hc E (subsume hp h hr)⟩

#print axioms standard_iff
#print axioms verifiedSearch

end Circuit
end Loop
end
end PublicExtraction
