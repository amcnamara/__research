import Mathlib.Tactic

namespace GuardedPrism

/-- Independent unit reservoir with a single seed. -/
def survives : ℕ → ℚ
  | 0 => 1
  | j+1 => survives j * (1 - 1 / ((j:ℚ)+2))

theorem retained (n : ℕ) : survives n = 1 / ((n:ℚ)+1) := by
  induction n with
  | zero => norm_num [survives]
  | succ j ih =>
    rw [survives,ih]
    push_cast
    have h1 : (j:ℚ)+1 ≠ 0 := by positivity
    have h2 : (j:ℚ)+2 ≠ 0 := by positivity
    rw [show (j:ℚ)+1+1 = j+2 by ring]
    field_simp
    all_goals first | ring1 | (ring_nf; simp)

def calls : ℕ → ℚ
  | 0 => 0
  | j+1 => calls j + survives j

theorem block_bound (j n : ℕ) :
    calls (j+n) ≤ calls j + (n:ℚ)/((j:ℚ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,calls,retained]
    push_cast
    rw [add_div,← add_assoc]
    exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem queries (bits : ℕ) : calls (2^bits) ≤ (bits:ℚ)+1 := by
  induction bits with
  | zero => norm_num [calls,survives]
  | succ k ih =>
    rw [pow_succ,mul_two]
    push_cast
    refine le_trans (block_bound _ _) (add_le_add ih ?_)
    apply (div_le_one (by positivity)).2
    linarith

/-- One iteration, conditioned on acceptance after a uniform hot rejection step.
    B is the heat envelope. D is the common multiplicity of each floor word. -/
theorem accepted_one (D B w h₀ h₁ : ℚ) (hd : D > 0) (hb : B > 0) (hw : w ≥ 0)
    (h0 : h₀ ≥ 0) (h1 : h₁ ≥ 0) :
    (D/(D+B) * (1 - 1/(w+1)) + B/(D+B) * (1/(w+1)) * (h₁/B)) /
    (D/(D+B) + B/(D+B) * (1/(w+1)) * ((h₀+h₁)/B)) =
    (D*w+h₁)/(D*(1+w)+h₀+h₁) := by
  have a : D+B ≠ 0 := by positivity
  have b : w+1 ≠ 0 := by positivity
  have c : D*(1+w)+h₀+h₁ ≠ 0 := by positivity
  apply (div_eq_div_iff (by positivity) c).2
  field_simp
  ring

def exactly (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

instance (a b c : Bool) : Decidable (exactly a b c) := by unfold exactly; infer_instance

theorem gate : ∀ a b o p q r : Bool,
    (exactly p q a ∧ exactly r o (!a) ∧ exactly q o (!b)) ↔
    o = (a && b) ∧ p = (!a && !b) ∧ q = (!a && b) ∧ r = (a && !b) := by
  decide

/-- x, u, v each pick a distinct slot. An incoming x can only use
    the remaining color. Conversely the rotation fills all three. -/
theorem tags : ∀ x u v z : Fin 3, x ≠ u → x ≠ v → u ≠ v →
    ((z ≠ u+1 ∧ z ≠ v+2 ∧ u+1 ≠ v+2) ↔
    (u = x+1 ∧ v = x+2 ∧ z = x)) := by
  decide

end GuardedPrism

#print axioms GuardedPrism.retained
#print axioms GuardedPrism.block_bound
#print axioms GuardedPrism.queries
#print axioms GuardedPrism.accepted_one
#print axioms GuardedPrism.gate
#print axioms GuardedPrism.tags
