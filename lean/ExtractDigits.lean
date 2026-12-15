import ExtractModular

/-! CNF is the incidence table of the two literals of each variable
in each clause. An empty row is a contradiction, a tautology is valid
padding. Variables and clauses need not be used exactly once. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Source

variable {n K : ℕ}

/-- A square table obtained by padding variables and clauses to common size. -/
abbrev CNF (n : ℕ) := Fin n → Fin n → Bit → Bool

def verify (M : CNF n) (x : Bits n) : Bool :=
  decide (∀ j, ∃ i, M j i (x i) = true)

def digit (x : Bits n) (k : ℕ) : ℕ :=
  if h : k < n then (x ⟨k,h⟩).val else 0

@[simp] theorem digit_at (x : Bits n) (i : Fin n) : digit x i.val = (x i).val := by
  simp [digit]

def low (x : Bits n) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k * digit x k + low x k

theorem low_lt (x : Bits n) (k : ℕ) : low x k < 2^k := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    have hh : digit x k ≤ 1 := by
      unfold digit
      split
      · rename_i h
        exact Nat.le_of_lt_succ (ZMod.val_lt (x ⟨k,h⟩))
      · decide
    have hu := Nat.mul_le_mul_left (2^k) hh
    rw [low,pow_succ]
    omega

theorem low_inj (x y : Bits n) (k : ℕ) (e : low x k = low y k) :
    ∀ i : Fin n, i.val < k → x i = y i := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    rw [low,low] at e
    have he : digit x k = digit y k := by
      have hl := low_lt x k
      have hr := low_lt y k
      rcases lt_trichotomy (digit x k) (digit y k) with h|h|h
      · have hh := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at hh
        omega
      · exact h
      · have hh := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at hh
        omega
    intro i hi
    by_cases hh : i.val = k
    · subst k
      exact ZMod.val_injective 2 (by simpa using he)
    · rw [he] at e
      exact ih (Nat.add_left_cancel e) i (by omega)

def value (x : Bits n) := low x n

theorem value_injective : Function.Injective (value (n := n)) :=
  fun x y e => funext fun i => low_inj x y n e i i.isLt

def mark (p : Prop) : Bit := by classical exact if p then 1 else 0

@[simp] theorem mark_iff (p : Prop) : mark p = 1 ↔ p := by
  by_cases h : p <;> simp [mark,h]

def sat (M : CNF n) (x : Bits n) (j : Fin n) (k : Fin (n+1)) : Bit :=
  mark (∃ i : Fin n, i.val < k.val ∧ M j i (x i) = true)

@[simp] theorem sat_start (M : CNF n) (x : Bits n) (j : Fin n) : sat M x j 0 = 0 := by
  simp [sat,mark]

theorem sat_step (M : CNF n) (x : Bits n) (j i : Fin n) :
    sat M x j i.succ = mark (sat M x j i.castSucc = 1 ∨ M j i (x i) = true) := by
  unfold sat
  rw [mark_iff]
  simp only [Fin.val_succ, show i.castSucc.val=i.val from rfl]
  congr 1
  apply propext
  constructor
  · rintro ⟨b,hb,h⟩
    by_cases hi : b = i
    · subst b; exact Or.inr h
    · exact Or.inl ⟨b,by omega,h⟩
  · rintro (⟨b,hb,h⟩|h)
    · exact ⟨b,by omega,h⟩
    · exact ⟨i,by omega,h⟩

theorem sat_end (M : CNF n) (x : Bits n) :
    verify M x = true ↔ ∀ j, sat M x j (Fin.last n) = 1 := by
  simp [verify,sat]

/-- The same modulus bound works for all original lengths at most K. -/
abbrev D (K : ℕ) := 2*(K*(K+1)+1)+1
abbrev Slots (K : ℕ) := Addr K (K+1)

def modulus (d : Slots K) := d.1.val + 1

def next (d : Slots K) (c : Fin (D K)) (b : Bit) : Fin (D K) :=
  ⟨(2*c.val + b.val) % modulus d,
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) d.1.isLt⟩

/-- The remaining k low-order bits act on the current remainder c. -/
def passes (x : Bits n) (d : Slots K) (k : Fin (n+1)) (c : Fin (D K)) : Bit :=
  mark ((2^k.val * c.val + low x k.val) % modulus d = d.2.val)

theorem passes_start (x : Bits n) (d : Slots K) (c : Fin (D K)) :
    passes x d 0 c = mark (c.val % modulus d = d.2.val) := by
  simp [passes,low]

theorem passes_step (x : Bits n) (d : Slots K) (i : Fin n) (c : Fin (D K)) :
    passes x d i.succ c = passes x d i.castSucc (next d c (x i)) := by
  simp only [passes,Fin.val_succ,show i.castSucc.val=i.val from rfl,next,low,digit_at,pow_succ]
  have he (a b c m : ℕ) : (a*(b%m)+c)%m = (a*b+c)%m := by
    rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  rw [he]
  congr 3
  ring

theorem passes_end (x : Bits n) (d : Slots K) :
    passes x d (Fin.last n) 0 = mark (value x % modulus d = d.2.val) := by
  simp [passes,value]

#print axioms value_injective
#print axioms passes_step
end Source
end
end PublicExtraction
