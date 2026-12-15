import ExtractMachine

/-! A fixed bounded-loop language for the caller. The only primitives are
elementary natural operations, reads of the input and random tape, bounded
summation, and a metered invocation of the finite-control machine. Invocations
supply the actual array by a subexpression with four more index variables. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Loop
open Source Schedule Machine

structure Env where
  n : ℕ
  matrix : CNF n
  stream : Stream
  index : ℕ → ℕ

namespace Env

def init {n : ℕ} (M : CNF n) (r : Stream) : Env := ⟨n,M,r,fun _ => 0⟩

def push (e : Env) (i : ℕ) : Env :=
  ⟨e.n,e.matrix,e.stream,fun j => if j=0 then i else e.index (j-1)⟩

def pop (e : Env) : Env := ⟨e.n,e.matrix,e.stream,fun i => e.index (i+1)⟩

@[simp] theorem pop_push (e : Env) (i : ℕ) : (e.push i).pop = e := rfl

def query (e : Env) (i j b : ℕ) : ℕ :=
  if hi : i < e.n then
    if hj : j < e.n then (e.matrix ⟨i,hi⟩ ⟨j,hj⟩ b).toNat else 0
  else 0

def cell (e : Env) (d i j k : ℕ) := (((e.push d).push i).push j).push k

def fit (e : Env) (s : ℕ) := e.n ≤ s ∧ ∀ i, e.index i ≤ s

end Env

inductive Op where
  | plus | times | cut | quot | rem | smaller | eq | larger | test | width | rounded | limited

def flag (p : Prop) : ℕ := by classical exact if p then 1 else 0

def Op.doOp (x y : ℕ) : Op → ℕ
  | .plus => x+y
  | .times => x*y
  | .cut => x-y
  | .quot => x/y
  | .rem => x%y
  | .smaller => flag (x<y)
  | .eq => flag (x=y)
  | .larger => max x y
  | .test => (x.testBit y).toNat
  | .width => Nat.clog 2 x
  | .rounded => nextPower x
  | .limited => min (2^x) y

inductive Expr where
  | const (k : ℕ)
  | size
  | top
  | old (a : Expr)
  | op (o : Op) (a b : Expr)
  | cond (c a b : Expr)
  | input (i j b : Expr)
  | coin (i : Expr)
  | total (n body : Expr)
  | invoke (C : Code) (width ticks bus tape fallback : Expr)

def invokeAt (C : Code) (width ticks : ℕ) (bus : ℕ → ℕ → ℕ → ℕ → ℕ)
    (w : ℕ → ℕ) (fallback : ℕ) : ℕ :=
  let p := restrict width (fun d i j k => (bus d.val i j k : Bit))
  let tape := Layout.extend (fun i : Fin ticks => (w i.val : Bit))
  ((C.out p tape ticks).getD (fallback : Bit)).val

def Expr.eval : Expr → Env → ℕ
  | .const k,_ => k
  | .size,e => e.n
  | .top,e => e.index 0
  | .old a,e => eval a e.pop
  | .op o a b,e => o.doOp (eval a e) (eval b e)
  | .cond c a b,e => if eval c e = 1 then eval a e else eval b e
  | .input i j b,e => e.query (eval i e) (eval j e) (eval b e)
  | .coin i,e => (e.stream (eval i e)).val
  | .total n body,e => ∑ i : Fin (eval n e), eval body (e.push i.val)
  | .invoke C width ticks bus tape fallback,e =>
    invokeAt C (eval width e) (eval ticks e)
      (fun d i j k => eval bus (e.cell d i j k))
      (fun i => eval tape (e.push i)) (eval fallback e)

/-- An a priori bound, also used as the instruction budget. The full bus
is priced even though a transition fetches only one bit. A loop body may
read every bit of a freshly prepared array again in a later iteration. -/
def Expr.budget : Expr → ℕ → ℕ
  | .const k,s => k+s+2
  | .size,s | .top,s => s+2
  | .old a,s | .coin a,s => budget a s + 2
  | .op _ a b,s => (budget a s + budget b s + 2)^2
  | .cond c a b,s | .input c a b,s =>
    budget c s + budget a s + budget b s + 3
  | .total n body,s =>
    let b := budget n s
    b + (b+1) * (budget body (s+b)+2)
  | .invoke C width ticks bus tape fallback,s =>
    let a := budget width s
    let b := budget ticks s
    a + b + budget fallback s + 15*(a+1)^3*(budget bus (s+a+15)+2) +
      (b+1)*(budget tape (s+b)+C.n+32)

theorem Op.fits (o : Op) {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    o.doOp x y ≤ (a+b+2)^2 := by
  have hl : 2*(a+b+1) ≤ (a+b+2)^2 := by nlinarith
  have hp : x*y ≤ (a+b+2)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  cases o <;> simp only [Op.doOp]
  · omega
  · exact hp
  · omega
  · have := Nat.div_le_self x y; omega
  · have := Nat.mod_le x y; omega
  · unfold flag; split <;> omega
  · unfold flag; split <;> omega
  · omega
  · cases x.testBit y <;> simp
    omega
  · have h : Nat.clog 2 x ≤ x :=
      (Nat.le_pow_iff_clog_le (by decide)).mp (Nat.lt_pow_self (by decide)).le
    omega
  · have := ceil_upper x; omega
  · omega

theorem Env.push_fit {e : Env} {s i b : ℕ} (h : e.fit s) (hi : i ≤ b) :
    (e.push i).fit (s+b) := by
  refine ⟨h.1.trans (Nat.le_add_right _ _),?_⟩
  intro j
  change (if j=0 then i else e.index (j-1)) ≤ _
  have := h.2 (j-1)
  split <;> omega

theorem Env.cell_fit {e : Env} {s b : ℕ} (h : e.fit s)
    {d i j k : ℕ} (hd : d < 15) (hi : i < b) (hj : j < b) (hk : k < b) :
    (e.cell d i j k).fit (s+b+15) := by
  refine ⟨h.1.trans (by omega),?_⟩
  intro t
  simp only [cell,push]
  split_ifs <;> first | omega | exact (h.2 _).trans (by omega)

theorem Expr.fits (a : Expr) (e : Env) (s : ℕ) (h : e.fit s) :
    a.eval e ≤ a.budget s := by
  induction a generalizing e s with
  | const => simp [eval,budget]; omega
  | size => exact h.1.trans (by simp [budget])
  | top => exact (h.2 0).trans (by simp [budget])
  | old a ih =>
    have h' : e.pop.fit s := ⟨h.1,fun i => h.2 (i+1)⟩
    exact (ih _ _ h').trans (by simp [budget])
  | op o a b ia ib => exact o.fits (ia _ _ h) (ib _ _ h)
  | coin i ih =>
    have hh := ZMod.val_lt (e.stream (i.eval e))
    rw [eval,budget]; omega
  | cond c a b hc ha hb =>
    have := ha _ _ h
    have := hb _ _ h
    rw [eval,budget]; split <;> omega
  | input i j b =>
    rw [eval,budget]
    unfold Env.query
    split_ifs <;> try omega
    generalize e.matrix _ _ _ = b₀
    cases b₀ <;> simp
  | total n body hn hi =>
    rw [eval,budget]
    have H := hn _ _ h
    apply le_trans (sum_le_card_nsmul _ _ (body.budget (s+n.budget s))
      (fun i _ => hi _ _ (Env.push_fit h (i.isLt.le.trans H))))
    rw [card_univ,Fintype.card_fin,smul_eq_mul]
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  | invoke C width ticks bus tape fallback =>
    rw [eval,budget]
    unfold invokeAt
    apply le_trans (Nat.le_of_lt (ZMod.val_lt _))
    dsimp only
    have hp := Nat.one_le_pow 3 (width.budget s + 1) (by omega)
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 15 hp)
      (show 2 ≤ bus.budget (s+width.budget s+15) + 2 by omega)
    omega

#print axioms Expr.fits
end Loop
end
end PublicExtraction
