import Mathlib

/-! Local masked reprint and signed mass after conditioning one effective row.
The generator and verifier are separate from these identities. -/
namespace ChoosingOneGenuineMaskedSite

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def nae (a b c : Bool) := (a || b || c) && (!a || !b || !c)

theorem maskedGate (a b c r : Bool) :
    maj (a ^^ r) (b ^^ r) (!r) = ((a || b) ^^ r) ∧
    nae (maj (a ^^ r) (b ^^ r) (!r)) (c ^^ r) r = (a || b || c) := by
  cases a <;> cases b <;> cases c <;> cases r <;> decide

def total : List Bool → Bool
  | [] => false
  | b :: l => b ^^ total l

def odd : List Bool → Bool
  | [] => false
  | _ :: l => !odd l

theorem maskedPrefix (r : Bool) (l : List Bool) :
    total (l.map (fun x => x ^^ r)) = (total l ^^ (odd l && r)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, total, ih, total, odd]
    cases b <;> cases r <;> cases odd l <;> cases total l <;> decide

theorem finish (r s : Bool) (l : List Bool) :
    ((s ^^ total (l.map (fun x => x ^^ r))) ^^ (odd l && r)) = (s ^^ total l) := by
  rw [maskedPrefix]
  cases r <;> cases s <;> cases odd l <;> cases total l <;> decide

variable {Q Γ Ω I : Type}

/-- The sampled target row differs from a free row by an offset independent
of that free row. Addition and subtraction coincide on a binary vector space. -/
def shift [AddCommGroup Q] (v : Γ → Q) : Q × Γ ≃ Q × Γ where
  toFun p := (p.1 - v p.2, p.2)
  invFun p := (p.1 + v p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype Q] [Fintype Γ] [Fintype Ω] [Fintype I]

/-- e i conditions precisely the row of name i, preserving the other coins.
d i may depend on the entire print. In particular it may vanish whenever
the algorithm names a different coordinate. All expressions are sums. -/
theorem choose (e : I → Q × Γ ≃ Ω) (d w : I → Ω → ℚ)
    (s : I → ℚ) (χ : Q → ℚ)
    (signs : ∀ i, |s i| = 1)
    (reading : ∀ i (a : Q × Γ), w i (e i a) = s i * χ a.1)
    (τ : ℚ)
    (gain : (Fintype.card I : ℚ) * τ <
      |∑ p : Ω, ∑ i : I, w i p * d i p|) :
    ∃ i, τ < |∑ a : Q × Γ, χ a.1 * d i (e i a)| := by
  rw [Finset.sum_comm] at gain
  by_contra! h
  apply (not_le_of_gt gain)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _ : I, τ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Equiv.sum_comp (e i) (fun p => w i p * d i p)]
      simp_rw [reading, mul_assoc]
      rw [← Finset.mul_sum, abs_mul, signs, one_mul]
      exact h i
    _ = _ := by simp

#print axioms maskedGate
#print axioms maskedPrefix
#print axioms finish
#print axioms shift
#print axioms choose

end ChoosingOneGenuineMaskedSite
