import PhysicalPnp.HotChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Exact Boolean gates from signed unit-strength fields and pair bonds. -/
namespace PhysicalPnp.IsingGates

open scoped BigOperators

inductive Lit (V : Type*) where
  | const (value : Bool)
  | spin (vertex : V) (negated : Bool)
  deriving DecidableEq

def Lit.eval (l : Lit V) (s : V → Bool) : Bool := match l with
  | .const b => b
  | .spin i negated => if negated then !(s i) else s i

@[simp] theorem Lit.eval_const (b : Bool) (s : V → Bool) : (Lit.const b).eval s=b := rfl

@[simp] theorem Lit.eval_spin (v : V) (neg : Bool) (s : V → Bool) :
    (Lit.spin v neg).eval s = if neg then !(s v) else s v := rfl

def Lit.source : Lit V → Option V
  | .const _ => none
  | .spin i _ => some i

def Lit.flip : Lit V → Lit V
  | .const b => .const (!b)
  | .spin i negated => .spin i (!negated)

@[simp] theorem Lit.eval_flip (l : Lit V) (s : V → Bool) : l.flip.eval s = !(l.eval s) := by
  cases l with
  | const b => rfl
  | spin i p => cases p <;> simp [eval,flip]

@[simp] theorem Lit.source_flip (l : Lit V) : l.flip.source=l.source := by cases l <;> rfl

structure Bond (V : Type*) where
  left : Lit V
  right : Lit V
  deriving DecidableEq

def Bond.endpoint (b : Bond V) (side : Bool) := if side then b.right else b.left

def Bond.cost (b : Bond V) (s : V → Bool) := HotChain.mismatch (b.left.eval s) (b.right.eval s)

def idle : Bond V := ⟨.const false,.const false⟩

@[simp] theorem idle_cost (s : V → Bool) : (idle : Bond V).cost s=0 := rfl

theorem cost_le (b : Bond V) (s : V → Bool) : b.cost s ≤ 1 := by
  unfold Bond.cost HotChain.mismatch
  split <;> decide

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- In spin coordinates each unit mismatch contributes (1−s₁s₂)/2. A constant
endpoint gives an external field and changing a literal's sign changes the coupling. -/
theorem ising_identity (b : Bond V) (s : V → Bool) :
    2*(b.cost s:ℤ) = 1-sign (b.left.eval s)*sign (b.right.eval s) := by
  have table : ∀ a c : Bool, 2*(HotChain.mismatch a c:ℤ)=1-sign a*sign c := by decide
  exact table _ _

/-- Exactly one inverted edge in a triangle. Its costs are one or three. -/
def triangle (x y w : Lit V) : Fin 3 → Bond V := ![⟨x,y.flip⟩,⟨y,w⟩,⟨w,x⟩]

def allThree (x y w : Bool) : ℕ := if x=y ∧ w≠x then 1 else 0

theorem triangle_identity (x y w : Lit V) (s : V → Bool) :
    (∑ j, (triangle x y w j).cost s) = 1+2*allThree (x.eval s) (y.eval s) (w.eval s) := by
  rw [Fin.sum_univ_three]
  change HotChain.mismatch (x.eval s) (y.flip.eval s) + HotChain.mismatch (y.eval s) (w.eval s)
    + HotChain.mismatch (w.eval s) (x.eval s) = _
  rw [Lit.eval_flip]
  cases x.eval s <;> cases y.eval s <;> cases w.eval s <;> decide

def triple (a b c : Fin 3 → α) : Fin 9 → α := Fin.append a (Fin.append b c)

private theorem sum_triple (a b c : Fin 3 → α) (f : α → ℕ) :
    (∑ i, f (triple a b c i)) = (∑ i, f (a i)) + ((∑ i, f (b i)) + ∑ i, f (c i)) := by
  rw [Fin.sum_univ_add (a:=3) (b:=6)]
  simp only [triple,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_add (a:=3) (b:=3) (fun i => f (Fin.append b c i))]
  simp only [Fin.append_left,Fin.append_right]

inductive Rule (V : Type*) where
  | equal (x y : Lit V)
  | implies (x y : Lit V)
  | andGate (x y w : Lit V)
  deriving DecidableEq

def Rule.check (r : Rule V) (s : V → Bool) := match r with
  | .equal x y => x.eval s == y.eval s
  | .implies x y => !(x.eval s) || y.eval s
  | .andGate x y w => w.eval s == (x.eval s && y.eval s)

def Rule.offset : Rule V → ℕ
  | .equal .. => 0
  | .implies .. => 1
  | .andGate .. => 3

def Rule.bond (r : Rule V) (k : Fin 9) : Bond V := match r with
  | .equal x y => if k=0 then ⟨x,y⟩ else idle
  | .implies x y => triple (triangle x y.flip (.const false)) (fun _ => idle) (fun _ => idle) k
  | .andGate x y w => triple (triangle x y w)
      (triangle w x.flip (.const false)) (triangle w y.flip (.const false)) k

/-- Each fully frustrated triangle contributes exactly two extra violations. -/
def Rule.excess (r : Rule V) (s : V → Bool) := match r with
  | .equal x y => HotChain.mismatch (x.eval s) (y.eval s)
  | .implies x y => 2*allThree (x.eval s) (!(y.eval s)) false
  | .andGate x y w => 2*(allThree (x.eval s) (y.eval s) (w.eval s)
      + allThree (w.eval s) (!(x.eval s)) false + allThree (w.eval s) (!(y.eval s)) false)

theorem rule_energy (r : Rule V) (s : V → Bool) :
    (∑ k, (r.bond k).cost s) = r.offset + r.excess s := by
  cases r with
  | equal x y =>
    have atSlot (k : Fin 9) : ((Rule.equal x y).bond k).cost s =
        if k=0 then HotChain.mismatch (x.eval s) (y.eval s) else 0 := by
      by_cases e : k=0 <;> simp [Rule.bond,e,Bond.cost,idle,HotChain.mismatch,Lit.eval]
    simp [atSlot,Rule.offset,Rule.excess]
  | implies x y =>
    rw [show (∑ k, ((Rule.implies x y).bond k).cost s) = _ from sum_triple _ _ _ (fun b : Bond V => b.cost s)]
    simp [Rule.offset,Rule.excess,triangle_identity]
  | andGate x y w =>
    rw [show (∑ k, ((Rule.andGate x y w).bond k).cost s) = _ from sum_triple _ _ _ (fun b : Bond V => b.cost s)]
    simp only [Rule.offset,Rule.excess,triangle_identity,Lit.eval_flip,Lit.eval_const]
    omega

def bitValue (b : Bool) : ℤ := if b then 1 else 0

/-- The usual quadratic AND penalty is obtained directly from the nine unit bonds. -/
theorem and_polynomial (x y w : Lit V) (s : V → Bool) :
    let a := bitValue (x.eval s)
    let b := bitValue (y.eval s)
    let c := bitValue (w.eval s)
    ((∑ k, ((Rule.andGate x y w).bond k).cost s : ℕ):ℤ) = 3+2*(a*b-2*a*c-2*b*c+3*c) := by
  dsimp only
  rw [rule_energy]
  have cube : ∀ a b c : Bool,
      ((3+2*(allThree a b c+allThree c (!a) false+allThree c (!b) false):ℕ):ℤ) =
      3+2*(bitValue a*bitValue b-2*bitValue a*bitValue c-2*bitValue b*bitValue c+3*bitValue c) := by decide
  exact cube _ _ _

theorem excess_band (r : Rule V) (s : V → Bool) :
    (if r.check s then 0 else 1) ≤ r.excess s ∧ r.excess s ≤ 6*(if r.check s then 0 else 1) := by
  let band (ok : Bool) (a : ℕ) := (if ok then 0 else 1) ≤ a ∧ a ≤ 6*(if ok then 0 else 1)
  have eqOK : ∀ a b : Bool, band (a==b) (HotChain.mismatch a b) := by decide
  have impOK : ∀ a b : Bool, band (!a || b) (2*allThree a (!b) false) := by decide
  have andOK : ∀ a b c : Bool, band (c==(a && b))
      (2*(allThree a b c+allThree c (!a) false+allThree c (!b) false)) := by decide
  cases r with
  | equal x y => exact eqOK _ _
  | implies x y => exact impOK _ _
  | andGate x y w => exact andOK _ _ _

def Lit.Supported (l : Lit V) (p : V → Prop) : Prop := ∀ i, l.source=some i → p i

@[simp] theorem Lit.support_flip (l : Lit V) (p : V → Prop) : l.flip.Supported p ↔ l.Supported p := by
  simp [Lit.Supported]

@[simp] theorem Lit.support_const (v : Bool) (p : V → Prop) : (Lit.const v).Supported p := by
  simp [Lit.Supported,Lit.source]

@[simp] theorem Lit.support_spin (i : V) (neg : Bool) (p : V → Prop) : (Lit.spin i neg).Supported p ↔ p i := by
  simp [Lit.Supported,Lit.source]

def Rule.Supports (r : Rule V) (p : V → Prop) := match r with
  | .equal x y | .implies x y => x.Supported p ∧ y.Supported p
  | .andGate x y w => x.Supported p ∧ y.Supported p ∧ w.Supported p

private theorem triangle_support (x y w : Lit V) (p : V → Prop)
    (hx : x.Supported p) (hy : y.Supported p) (hw : w.Supported p) (k : Fin 3) (side : Bool) :
    ((triangle x y w k).endpoint side).Supported p := by
  fin_cases k <;> cases side <;> simp [triangle,Bond.endpoint,hx,hy,hw]

private theorem append_all {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (p : α → Prop)
    (ha : ∀ i,p (a i)) (hb : ∀ i,p (b i)) (k : Fin (m+n)) : p (Fin.append a b k) :=
  Fin.addCases (motive := fun i => p (Fin.append a b i))
    (fun i => by simpa using ha i) (fun i => by simpa using hb i) k

private theorem triple_all {a b c : Fin 3 → α} (p : α → Prop)
    (ha : ∀ i,p (a i)) (hb : ∀ i,p (b i)) (hc : ∀ i,p (c i)) (k : Fin 9) : p (triple a b c k) :=
  append_all a (Fin.append b c) p ha (append_all b c p hb hc) k

theorem endpoint_supported (r : Rule V) (p : V → Prop) (h : r.Supports p)
    (k : Fin 9) (side : Bool) : ((r.bond k).endpoint side).Supported p := by
  have hid : (idle.endpoint side).Supported p := by cases side <;> simp [idle,Bond.endpoint]
  cases r with
  | equal x y =>
    by_cases e : k=0 <;> cases side <;> simp_all [Rule.bond,Rule.Supports,Bond.endpoint,idle]
  | implies x y =>
    obtain ⟨hx,hy⟩ := h
    exact triple_all (a:=triangle x y.flip (.const false)) (b:=fun _ => idle) (c:=fun _ => idle)
      (fun e : Bond V => (e.endpoint side).Supported p) (fun j => triangle_support x y.flip (.const false) p hx (by simpa using hy) (Lit.support_const false p) j side)
      (fun _ => hid) (fun _ => hid) k
  | andGate x y w =>
    obtain ⟨hx,hy,hw⟩ := h
    exact triple_all (a:=triangle x y w) (b:=triangle w x.flip (.const false)) (c:=triangle w y.flip (.const false))
      (fun e : Bond V => (e.endpoint side).Supported p) (fun j => triangle_support x y w p hx hy hw j side)
      (fun j => triangle_support w x.flip (.const false) p hw (by simpa using hx) (Lit.support_const false p) j side)
      (fun j => triangle_support w y.flip (.const false) p hw (by simpa using hy) (Lit.support_const false p) j side) k

end PhysicalPnp.IsingGates
