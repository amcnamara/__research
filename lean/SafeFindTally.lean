import SafeFindNetworkCost

/-! Little-endian words and the split used for each end-around carry. -/
namespace SafeFind.Strip

def tally (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally x i + 2^i * (x i).toNat

def digit (x i : ℕ) := rem (quot x (clip x i)) 2 == 1

variable {x y : ℕ → Bool} {r k i n : ℕ}

theorem tally_eq (h : ∀ i, i<k → x i = y i) : tally x k = tally y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally,tally,h k (by omega),ih (fun i z => h i (by omega))]

theorem tally_lt (x : ℕ → Bool) (k : ℕ) : tally x k < 2^k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally,Nat.pow_succ]
    cases x k <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] <;> omega

theorem split_at (x : ℕ → Bool) (r k : ℕ) :
    tally x (r+k) = tally x r + 2^r * tally (fun i => x (r+i)) k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [←Nat.add_assoc,tally,ih,tally,Nat.pow_add,Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

theorem low_bits (x : ℕ → Bool) (r k : ℕ) :
    tally x (r+k) % 2^r = tally x r := by
  rw [split_at,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (tally_lt _ _)]

theorem high_bits (x : ℕ → Bool) (r k : ℕ) :
    tally x (r+k) / 2^r = tally (fun i => x (r+i)) k := by
  rw [split_at,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (tally_lt x r),Nat.zero_add]

theorem zero_tally :
    tally x k = 0 ↔ ∀ i, i<k → x i = false := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    have pos := Nat.pow_pos (n:=k) (by decide : 0<2)
    rw [tally]
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · exact ih.mp (by omega) _ lt
      · cases he : x i with
        | false => rfl
        | true => simp [he] at h
    · intro h
      rw [ih.mpr (fun i u => h i (by omega)),h _ (by omega)]
      rfl

theorem pad_tally (h : ∀ i, r ≤ i → i < k → x i = false) (rk : r ≤ k) :
    tally x k = tally x r := by
  have z : tally (fun i => x (r+i)) (k-r) = 0 :=
    zero_tally.mpr (fun i hi => h _ (by omega) (by omega))
  exact (congrArg (tally x) (Nat.add_sub_of_le rk).symm).trans (by
    rw [split_at,z,Nat.mul_zero,Nat.add_zero])

theorem tally_complement (x : ℕ → Bool) (k : ℕ) :
    tally x k + tally (fun i => !x i) k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally,tally,Nat.pow_succ]
    cases x k <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,
      Bool.toNat_true,Nat.mul_zero,Nat.mul_one] <;> omega

theorem full_tally :
    tally x k + 1 = 2^k ↔ ∀ i, i<k → x i = true := by
  have h := tally_complement x k
  have eq : tally x k + 1 = 2^k ↔ tally (fun i => !x i) k = 0 := by omega
  rw [eq,zero_tally]
  simp

theorem digit_eq (x i : ℕ) : (digit x i).toNat = (x/2^i)%2 := by
  have d : quot x (clip x i) = x/2^i := by
    unfold quot clip
    rcases le_total (x+2) (2^i) with h|h
    · rw [Nat.min_eq_left h,Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
    · rw [Nat.min_eq_right h]
  unfold digit rem
  rw [d]
  have t := Nat.mod_lt (x/2^i) (by decide : 0<2)
  rcases (show (x/2^i)%2 = 0 ∨ (x/2^i)%2 = 1 by omega) with e|e <;> rw [e] <;> rfl

theorem digit_tally (x k : ℕ) : tally (digit x) k = x%2^k := by
  induction k with
  | zero => simp [tally,Nat.mod_one]
  | succ k ih =>
    rw [tally,ih,digit_eq,Nat.pow_succ,←Nat.mod_mul_right_div_self]
    have e := Nat.mod_add_div (x%(2^k*2)) (2^k)
    rw [Nat.mod_mul_right_mod] at e
    exact e

theorem digit.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => digit (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => digit p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold digit
  find_prog

end SafeFind.Strip
