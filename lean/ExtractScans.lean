import ExtractBounded

/-! A serial charge rather than a unit price for arbitrarily long operands.
Each counter holds a string of marks. A sweep may inspect, copy or erase
that string. The only surviving arithmetic operations compare two strings
or repeat truncating doublings once per mark of the exponent. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Serial

def sweep (n : ℕ) := 256 * (n+2)^4

theorem positive (n : ℕ) : 1 ≤ sweep n := by unfold sweep; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem mono {a b : ℕ} (h : a ≤ b) : sweep a ≤ sweep b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

/-- A counter implementation, using one head at a time. In the successor
case first compute the previous register, then scan it twice to populate
a new register, stopping at the given end marker. -/
def sat : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,_+1 => 0
  | x+1,y+1 => sat x y + 1

theorem sat_eq (x y : ℕ) : sat x y = min x y := by
  induction x generalizing y with
  | zero => cases y <;> simp [sat]
  | succ x ih =>
    cases y with
    | zero => simp [sat]
    | succ y => rw [sat,ih]; omega

def cappedScan (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (sat 1 b,b+4)
  | k+1 =>
    let (z,t) := cappedScan b k
    (sat (z+z) b,t+4*z+2*b+10)

theorem capped_value (b k : ℕ) : (cappedScan b k).1 = min (2^k) b := by
  rw [← Unary.doubles_eq]
  induction k with
  | zero => simp [Unary.doubles,cappedScan,sat_eq]
  | succ k ih => simp [Unary.doubles,cappedScan,sat_eq,ih]

theorem capped_steps (b k : ℕ) : (cappedScan b k).2 ≤ (k+1)*(6*b+10) := by
  induction k with
  | zero => simp [cappedScan]; omega
  | succ k ih =>
    simp only [cappedScan,capped_value]
    rw [Nat.add_mul (k+1),one_mul]
    omega

theorem capped_fee {b k u : ℕ} (hb : b ≤ u) (hk : k ≤ u) :
    (cappedScan b k).2 ≤ sweep u := by
  apply le_trans (capped_steps b k)
  have h : (k+1)*(6*b+10) ≤ (u+2)*(256*(u+2)) := Nat.mul_le_mul (by omega) (by omega)
  apply h.trans
  unfold sweep
  rw [mul_left_comm,← pow_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem charge {a b x y z r : ℕ} (ha : a ≤ x*r) (hb : b ≤ y*r) (hz : z ≤ r) :
    a + b + z ≤ (x+y+1)*r := by rw [Nat.add_mul,one_mul,Nat.add_mul]; omega

theorem sum_charge {I : Type} [Fintype I] {f g : I → ℕ} {r : ℕ}
    (h : ∀ i, f i ≤ g i*r) : (∑ i, f i) ≤ (∑ i, g i)*r := by
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => h i

end Serial

theorem Expr.value_bound {a : Expr} {b : ℕ} {v : Env} (h : a.bounded b v) :
    a.eval v ≤ b := by
  induction a generalizing v with
  | const | size | top => exact h
  | old _ ih => exact ih h
  | coin => exact h.2
  | op => exact h.2.2
  | cond | input => exact h.2.2.2
  | total => exact h.2.2 univ
  | invoke => exact h.2.2.2.2.2.2.2

open Serial

/-- A local allowance for each action. It uses that action's actual
arguments. Table lookups include a scan of the dense table, and a sent
address is also charged if the address lies outside the table. -/
def Expr.serial : Expr → Env → ℕ
  | .const k,_ => sweep k
  | .size,v => sweep v.n
  | .top,v => sweep (v.index 0)
  | .old a,v => serial a v.pop + sweep (a.eval v.pop)
  | .coin a,v => serial a v + sweep (a.eval v)
  | .op _ a c,v => serial a v + serial c v + sweep (max (a.eval v) (c.eval v))
  | .cond p a c,v | .input p a c,v =>
    serial p v + serial a v + serial c v +
      sweep (max v.n (max (p.eval v) (max (a.eval v) (c.eval v))))
  | .total n body,v =>
    let u := n.eval v
    let s := (Expr.total n body).eval v
    serial n v + sweep u + ∑ i : Fin u, (serial body (v.push i.val) + sweep (max u s))
  | .invoke C w t p s f,v =>
    let a := w.eval v
    let b := t.eval v
    let c := 15*a^3 + b + C.n + 32
    let fill := ∑ d : Fin 15, ∑ i : Fin a, ∑ j : Fin a, ∑ k : Fin a,
      (serial p (v.cell d.val i.val j.val k.val) +
        sweep (max c (p.eval (v.cell d.val i.val j.val k.val))))
    let clock := ∑ i : Fin b, (serial s (v.push i.val) + sweep (max c (s.eval (v.push i.val))))
    serial w v + serial t v + serial f v + fill + clock + sweep (max c (f.eval v))

theorem Serial.join {a b x r : ℕ} (h : a ≤ x*r) (hb : b ≤ r) :
    a+b ≤ (x+1)*r := by rw [Nat.add_mul,one_mul]; omega

theorem Serial.pair {a b x y r : ℕ} (ha : a ≤ x*r) (hb : b ≤ y*r) :
    a+b ≤ (x+y)*r := by rw [Nat.add_mul]; omega

set_option maxRecDepth 2048 in
theorem Expr.serial_bound (a : Expr) (v : Env) (b : ℕ) (hv : v.n ≤ b)
    (h : a.bounded b v) : a.serial v ≤ a.work v * sweep b := by
  induction a generalizing v with
  | const | size | top => rw [serial,work,one_mul]; exact Serial.mono h
  | old a ha =>
    rw [serial,work]
    exact join (ha v.pop hv h) (Serial.mono (value_bound h))
  | coin a ha =>
    rw [serial,work]
    exact join (ha v hv h.1) (Serial.mono (value_bound h.1))
  | op o a c ha hc =>
    rw [serial,work]
    exact charge (ha _ hv h.1) (hc _ hv h.2.1)
      (Serial.mono (max_le (value_bound h.1) (value_bound h.2.1)))
  | cond p a c hp ha hc | input p a c hp ha hc =>
    rw [serial,work]
    exact charge (pair (hp _ hv h.1) (ha _ hv h.2.1)) (hc _ hv h.2.2.1)
      (Serial.mono (max_le hv (max_le (value_bound h.1) (max_le
        (value_bound h.2.1) (value_bound h.2.2.1)))))
  | total n body hn hb =>
    rw [serial,work]
    have hl := value_bound h.1
    exact pair (join (hn _ hv h.1) (Serial.mono hl))
      (sum_charge fun i => join (hb _ hv (h.2.1 i))
        (Serial.mono (max_le hl (value_bound h))))
  | invoke C w t p s f hw ht hp hs hf =>
    rw [serial,work]
    have hc := h.2.2.2.2.2.1
    refine join (pair (pair (pair (pair (hw _ hv h.1) (ht _ hv h.2.1))
      (hf _ hv h.2.2.1)) ?_) ?_) (Serial.mono (max_le hc (value_bound h.2.2.1)))
    · exact sum_charge fun d => sum_charge fun i => sum_charge fun j => sum_charge fun k =>
        join (hp _ hv (h.2.2.2.1 d i j k)) (Serial.mono (max_le hc
          (value_bound (h.2.2.2.1 d i j k))))
    · apply sum_charge
      intro i
      exact (join (hs (v.push i.val) hv (h.2.2.2.2.1 i)) (Serial.mono (max_le hc
        (value_bound (h.2.2.2.2.1 i))))).trans (Nat.mul_le_mul_right _ (by omega))

#print axioms Expr.serial_bound

namespace SearchCode

def serial (S : SearchCode) {n : ℕ} (M : CNF n) (s : Stream) : ℕ :=
  let v := Env.init M s
  (2*n*n + n + 1)*sweep n + S.length.serial (blank n) +
    S.coins n*sweep (S.coins n) + S.live.serial v +
    ∑ i : Fin n, (S.digit.serial (v.push i.val) + sweep n)

theorem serial_bound (S : SearchCode) {n b : ℕ} (M : CNF n) (s : Stream)
    (h : S.bound n ≤ b) : S.serial M s ≤ b*sweep b := by
  obtain ⟨hn,hc,hl,hy,hd⟩ := S.registers M s h
  have hv : n ≤ b := by omega
  apply le_trans _ (Nat.mul_le_mul_right _ ((S.clock M s).trans h))
  refine pair (pair (pair (pair (Nat.mul_le_mul_left _ (Serial.mono hv))
    (S.length.serial_bound (blank n) _ hv hl))
    (Nat.mul_le_mul_left _ (Serial.mono hc)))
    (S.live.serial_bound (Env.init M s) _ hv hy)) ?_
  exact sum_charge fun i => join (S.digit.serial_bound ((Env.init M s).push i.val)
    _ hv (hd i)) (Serial.mono hv)

theorem poly_serial (S : SearchCode) :
    Poly fun n => S.bound n * sweep (S.bound n) :=
  S.poly.mul ((Poly.const 256).mul ((S.poly.add (Poly.const 2)).pow 4))

end SearchCode

#print axioms capped_fee
#print axioms SearchCode.serial_bound
#print axioms SearchCode.poly_serial

end Loop
end
end PublicExtraction
