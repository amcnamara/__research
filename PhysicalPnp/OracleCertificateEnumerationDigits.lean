import PhysicalPnp.OracleCertificateTransferReplay

/-! Little-endian binary arithmetic on the same fixed-width register
as the stage checker. The initial count n-1 determines the width.
Subsequent decrements retain leading zeroes. -/
namespace PhysicalPnp.OracleCertificateEnumeration

def value : Word → ℕ
  | [] => 0 | b::s => 2*value s + b.toNat

def increment : Word → Word
  | [] => [true] | false::s => true::s | true::s => false::increment s

def decrement : Word → Option Word
  | [] => none | true::s => some (false::s) | false::s => (decrement s).map (true::·)

def digits : ℕ → Word
  | 0 => [] | n+1 => increment (digits n)

theorem value_increment (s : Word) : value (increment s) = value s+1 := by
  induction s with | nil => rfl | cons a s ih => cases a <;> simp [increment,value,ih]; omega

theorem digits_value (n : ℕ) : value (digits n)=n := by
  induction n <;> simp_all [digits,value,value_increment]

theorem value_bound (s : Word) : value s < 2^s.length := by
  induction s with | nil => decide | cons a s ih => cases a <;> simp [value,pow_succ] <;> omega

theorem value_register (s : Word) : (BitVec.ofBoolListLE s).toNat = value s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [BitVec.ofBoolListLE,BitVec.toNat_concat,ih,value,Nat.mul_comm 2]

private theorem inc_width (s : Word) :
    (increment s).length = if value s+1=2^s.length then s.length+1 else s.length := by
  induction s with
  | nil => decide
  | cons a s ih =>
    have cap := value_bound s
    cases a <;> simp only [increment,value,List.length_cons,pow_succ,Bool.toNat_false,Bool.toNat_true,ih]
    all_goals split_ifs <;> omega

private theorem digits_lower (n : ℕ) :
    ∀ k < (digits n).length, 2^k ≤ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    intro k hk
    rw [digits,inc_width,digits_value] at hk
    split at hk
    next bigger =>
      have le : k ≤ (digits n).length := by omega
      exact (Nat.pow_le_pow_right (by decide) le).trans_eq bigger.symm
    next => exact (ih k hk).trans (Nat.le_succ _)

theorem digits_length (n : ℕ) : (digits n).length = Nat.clog 2 (n+1) := by
  apply Nat.le_antisymm
  · by_contra! short
    have low := digits_lower n _ short
    have high := Nat.le_pow_clog (b:=2) (by decide) (n+1)
    omega
  · apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    simpa only [digits_value] using value_bound (digits n)

theorem width_le (n : ℕ) : (digits n).length ≤ n := by
  rw [digits_length,←Nat.le_pow_iff_clog_le (by decide : 1<2)]
  exact Nat.lt_two_pow_self

theorem decrement_spec (s : Word) :
    match decrement s with
    | none => value s=0
    | some t => t.length=s.length ∧ value s=value t+1 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | true => simp [decrement,value]
    | false =>
      cases h : decrement s <;> simp [decrement,h,value] at ih ⊢ <;> omega

end PhysicalPnp.OracleCertificateEnumeration
