import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Fixed-width little-endian words with ripple-carry addition and
shift-and-add multiplication. The circuit reads the multiplier bits once,
with at most two width-sized carry scans per bit. -/

namespace PhysicalPnp.WarmCavityMaterialize

inductive Word : ℕ → Type
  | nil : Word 0
  | bit (lo : Bool) (hi : Word n) : Word (n+1)

namespace Word

def value : Word n → ℕ
  | .nil => 0
  | .bit b w => b.toNat + 2*value w

def ofNat : (n : ℕ) → ℕ → Word n
  | 0,_ => .nil
  | n+1,k => .bit (k%2==1) (ofNat n (k/2))

theorem fits (w : Word n) : w.value < 2^n := by
  induction w with
  | nil => decide
  | bit b w ih => cases b <;> simp only [value,Bool.toNat_false,Bool.toNat_true,pow_succ] <;> omega

theorem ofNat_mod (n k : ℕ) : (ofNat n k).value ≡ k [MOD 2^n] := by
  induction n generalizing k with
  | zero => simp [ofNat,value,Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    have bitEq : (k%2==1).toNat = k%2 := by
      rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]
    have h := (ih (k/2)).mul_left' 2
    rw [ofNat,value,bitEq,pow_succ']
    have sum := (Nat.ModEq.refl (k%2)).add h
    simpa only [Nat.mod_add_div] using sum

/-- Five Boolean gates per full-adder cell, sharing the first XOR. -/
def cell (a b c : Bool) : Bool × Bool :=
  let x := a ^^ b
  (x ^^ c,(a && b) || (x && c))

private theorem cell_eq (a b c : Bool) :
    (cell a b c).1.toNat + 2*(cell a b c).2.toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

def carry : (x y : Word n) → Bool → Word n × Bool
  | .nil,.nil,c => (.nil,c)
  | .bit a xs,.bit b ys,c =>
    let p := cell a b c
    let h := carry xs ys p.2
    (.bit p.1 h.1,h.2)

theorem carry_eq (x y : Word n) (c : Bool) :
    (carry x y c).1.value + 2^n*(carry x y c).2.toNat = x.value+y.value+c.toNat := by
  induction x generalizing c with
  | nil => cases y; simp [carry,value]
  | bit a xs ih =>
    cases y with
    | bit b ys =>
      have head := cell_eq a b c
      have tail := ih ys (cell a b c).2
      simp only [carry,value,pow_succ]
      nlinarith only [head,tail]

def add (x y : Word n) : Word n := (carry x y false).1

theorem add_mod (x y : Word n) : (add x y).value ≡ x.value+y.value [MOD 2^n] := by
  have h := carry_eq x y false
  simp only [Bool.toNat_false,Nat.add_zero] at h
  rw [← h]
  simp [Nat.ModEq,add,Nat.add_mod]

/-- The high part is doubled with the same carry circuit. A true low bit
adds the multiplicand once more. All words have the chosen output width. -/
def mul (x : Word n) : Word k → Word n
  | .nil => ofNat n 0
  | .bit b ys =>
    let high := mul x ys
    let doubled := add high high
    if b then add x doubled else doubled

theorem mul_mod (x : Word n) (y : Word k) : (mul x y).value ≡ x.value*y.value [MOD 2^n] := by
  induction y with
  | nil => simpa [mul,value] using ofNat_mod n 0
  | bit b ys ih =>
    have dbl := (add_mod (mul x ys) (mul x ys)).trans (ih.add ih)
    cases b
    · simpa [mul,value,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_mul] using dbl
    · have h := (add_mod x (add (mul x ys) (mul x ys))).trans ((Nat.ModEq.refl x.value).add dbl)
      simpa [mul,value,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_mul] using h

theorem exact_of_mod (x : Word n) {k : ℕ} (h : x.value ≡ k [MOD 2^n]) (fit : k < 2^n) :
    x.value = k := by
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (fits x),Nat.mod_eq_of_lt fit] using h

/-- Count data/bit-cell operations, including list cases, emits and return
carry. Each full-adder cell contains exactly five logical gates. -/
def addCost (w : ℕ) := 12*w+4

def mulCost (width : ℕ) : Word k → ℕ
  | .nil => width+1
  | .bit b ys => mulCost width ys + addCost width + (if b then addCost width else 0) + 6

theorem mul_cost_bound (width : ℕ) (y : Word k) :
    mulCost width y ≤ width+1+k*(2*addCost width+6) := by
  induction y with
  | nil => simp [mulCost]
  | bit b ys ih => cases b <;> simp only [mulCost,ite_true,Bool.false_eq_true,if_false,
      Nat.add_mul,Nat.one_mul] <;> omega

theorem primitive_budget (w : ℕ) (x : Word w) :
    addCost w ≤ 40*(w+1)^2 ∧ mulCost w x ≤ 40*(w+1)^2 := by
  have h := mul_cost_bound w x
  unfold addCost at *
  constructor <;> nlinarith

end Word
end PhysicalPnp.WarmCavityMaterialize
