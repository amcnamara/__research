import PhysicalPnp.ClauseProductEncodingCore

/-! Executable upper and lower biases on a common dyadic grid. One extra
fractional bit permits perturbation by one complete grid step at every site. -/

namespace PhysicalPnp.ClauseProductEncoding

def budget (m : ℕ) : ℚ := 1/(2*((m:ℚ)+1))

def precision (m : ℕ) : ℕ := (m+1).log2+2

def denominator (m extra : ℕ) : ℕ := 2^(precision m+extra)

def quantum (m extra : ℕ) : ℚ := 1/(denominator m extra : ℚ)

def errorAt (p : Fin n→ℚ) (w : Word n) (i : Fin n) := if w i then 1-p i else p i

theorem budget_pos (m : ℕ) : 0<budget m := by unfold budget; positivity

theorem total_budget (m : ℕ) : (m:ℚ)*budget m<1/2 := by
  unfold budget
  rw [mul_one_div]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

theorem denominator_bounds (m : ℕ) :
    2*(m+1)<denominator m 0 ∧ denominator m 0≤4*(m+1) := by
  have lo := @Nat.lt_log2_self (m+1)
  have hi := @Nat.log2_self_le (m+1) (by omega)
  simp only [denominator,precision,Nat.add_zero,pow_succ] at lo ⊢
  omega

theorem denominator_mono (m extra : ℕ) : denominator m 0≤denominator m extra :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem denominator_two (m extra : ℕ) : 2<denominator m extra := by
  have h := (denominator_bounds m).1.trans_le (denominator_mono m extra)
  omega

theorem quantum_pos (m extra : ℕ) : 0<quantum m extra := by
  have h : 0<(denominator m extra:ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt (denominator_two m extra))
  exact one_div_pos.mpr h

theorem quantum_lt_budget (m extra : ℕ) : quantum m extra<budget m := by
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (denominator_bounds m).1.trans_le (denominator_mono m extra)

theorem twice_quantum (m extra : ℕ) : quantum m (extra+1)+quantum m (extra+1)=quantum m extra := by
  have h : denominator m (extra+1)=denominator m extra*2 := by
    simp only [denominator,← Nat.add_assoc,pow_succ]
  unfold quantum
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Each site stores one of two strictly interior numerators as an actual
fixed-width word. The shared denominator is implicit in the word length. -/
def code (m extra : ℕ) (v : Bool) : BitVec (precision m+extra) :=
  let D := denominator m extra
  let k := if v then D-1 else 1
  let h : k<D := by
    have pos := denominator_two m extra
    cases v <;> simp only [k,Bool.false_eq_true,if_false,if_true,D] <;> omega
  BitVec.ofFin ⟨k,h⟩

def field (m extra : ℕ) (w : Word n) (i : Fin n) : ℚ :=
  ((code m extra (w i)).toNat:ℚ)/(denominator m extra:ℚ)

theorem field_eq (m extra : ℕ) (w : Word n) (i : Fin n) :
    field m extra w i=if w i then 1-quantum m extra else quantum m extra := by
  have pos := denominator_two m extra
  have nz : (denominator m extra:ℚ)≠0 := by exact_mod_cast (by omega : denominator m extra≠0)
  cases h : w i
  · simp [field,code,h,quantum]
  · simp only [field,code,h,if_true,BitVec.toNat_ofFin,Fin.val_mk,quantum,
      Nat.cast_sub (show 1≤denominator m extra by omega),Nat.cast_one]
    field_simp

theorem field_error (m extra : ℕ) (w : Word n) (i : Fin n) :
    errorAt (field m extra w) w i=quantum m extra := by
  cases h : w i <;> simp [errorAt,field_eq,h]

theorem field_interior (m extra : ℕ) (w : Word n) (i : Fin n) :
    0<field m extra w i ∧ field m extra w i<1 := by
  have pos := quantum_pos m extra
  have one : (1:ℚ)<denominator m extra := by
    have two : (2:ℚ)<denominator m extra := by exact_mod_cast denominator_two m extra
    linarith
  have small : quantum m extra<1 := by
    simpa only [quantum,div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℚ)<1) one
  cases h : w i <;> rw [field_eq,h] <;>
    simp only [Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith

/-- The witness choices can also be read directly from the two field codes. -/
theorem field_decodes (m extra : ℕ) (w : Word n) (i : Fin n) :
    decide (1/2<field m extra w i)=w i := by
  have small : quantum m extra<1/2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact_mod_cast denominator_two m extra
  cases h : w i <;> simp [field_eq,h] <;> linarith

theorem perturbed_error (m extra : ℕ) (w : Word n) (p : Fin n→ℚ) (i : Fin n) (τ : ℚ)
    (close : |p i-field m extra w i|≤τ) :
    errorAt p w i≤quantum m extra+τ := by
  obtain ⟨lo,hi⟩ := abs_le.mp close
  cases h : w i <;> simp [field_eq,h,errorAt] at lo hi ⊢ <;> linarith

/-- One guard bit tolerates an independent additive error as large as one
grid step at every site while retaining the target bit-error guarantee. -/
theorem one_step (m : ℕ) (w : Word n) (p : Fin n→ℚ)
    (close : ∀ i,|p i-field m 1 w i|≤quantum m 1) (i : Fin n) :
    errorAt p w i<budget m := by
  have bound := perturbed_error m 1 w p i _ (close i)
  exact bound.trans_lt ((twice_quantum m 0) ▸ quantum_lt_budget m 0)

end PhysicalPnp.ClauseProductEncoding
