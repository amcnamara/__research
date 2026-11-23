import PhysicalPnp.Padding
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact elimination of a quadratic Boolean polynomial's signed sum. -/

namespace PhysicalPnp.QuadraticPhase

open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool

structure Meter (α : Type) where
  value : α
  work : ℕ
  deriving Repr

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The first coefficient is the coefficient of the first variable. -/
inductive Aff : ℕ → Type where
  | base (b : Bool) : Aff 0
  | cons {n} (head : Bool) (tail : Aff n) : Aff (n + 1)
  deriving Repr

/-- A row represents x₀ times an affine form on the tail, plus a quadratic remainder. -/
inductive Quad : ℕ → Type where
  | base (b : Bool) : Quad 0
  | row {n} (linear : Aff n) (tail : Quad n) : Quad (n + 1)
  deriving Repr

def Aff.eval {n} : Aff n → Bits n → Bool
  | .base b, _ => b
  | .cons a l, x => (a && x 0).xor (l.eval (Fin.tail x))

def Quad.eval {n} : Quad n → Bits n → Bool
  | .base b, _ => b
  | .row a q, x => (x 0 && a.eval (Fin.tail x)).xor (q.eval (Fin.tail x))

/-- Compute c + s*a + t*b in one traversal. Each work unit processes one coefficient cell. -/
def mix {n} (c s t : Bool) : Aff n → Aff n → Meter (Aff n)
  | .base a, .base b => ⟨.base ((c.xor (s && a)).xor (t && b)), 1⟩
  | .cons u a, .cons v b =>
    let r := mix c s t a b
    ⟨.cons ((s && u).xor (t && v)) r.value, r.work + 1⟩

theorem mix_eval {n} (c s t : Bool) (a b : Aff n) (x : Bits n) :
    (mix c s t a b).value.eval x = (c.xor (s && a.eval x)).xor (t && b.eval x) := by
  induction a with
  | base a => cases b; rfl
  | cons u a ih =>
    cases b with
    | cons v b =>
      simp only [mix, Aff.eval, ih]
      generalize a.eval (Fin.tail x) = A
      generalize b.eval (Fin.tail x) = B
      generalize x 0 = X
      clear ih
      decide +revert

def add {n} : Quad n → Quad n → Meter (Quad n)
  | .base a, .base b => ⟨.base (a.xor b), 1⟩
  | .row a q, .row b r =>
    let l := mix false true true a b
    let tail := add q r
    ⟨.row l.value tail.value, l.work + tail.work + 1⟩

theorem add_eval {n} (q r : Quad n) (x : Bits n) :
    (add q r).value.eval x = (q.eval x).xor (r.eval x) := by
  induction q with
  | base => cases r; rfl
  | row a q ih =>
    cases r with
    | row b r =>
      simp only [add, Quad.eval, mix_eval, ih]
      generalize a.eval (Fin.tail x) = A
      generalize b.eval (Fin.tail x) = B
      generalize q.eval (Fin.tail x) = Q
      generalize r.eval (Fin.tail x) = R
      generalize x 0 = X
      decide +revert

/-- The product of affine forms is quadratic since x² = x on Boolean inputs. -/
def product {n} : Aff n → Aff n → Meter (Quad n)
  | .base a, .base b => ⟨.base (a && b), 1⟩
  | .cons u a, .cons v b =>
    let l := mix (u && v) v u a b
    let tail := product a b
    ⟨.row l.value tail.value, l.work + tail.work + 1⟩

theorem product_eval {n} (a b : Aff n) (x : Bits n) :
    (product a b).value.eval x = (a.eval x && b.eval x) := by
  induction a with
  | base => cases b; rfl
  | cons u a ih =>
    cases b with
    | cons v b =>
      simp only [product, Quad.eval, Aff.eval, mix_eval, ih]
      generalize a.eval (Fin.tail x) = A
      generalize b.eval (Fin.tail x) = B
      generalize x 0 = X
      decide +revert

/-- Solve for one variable in terms of later coordinates of the remaining assignment. -/
inductive Cut : ℕ → Type where
  | first {n} (rhs : Aff n) : Cut n
  | later {n} (p : Cut n) : Cut (n + 1)
  deriving Repr

def Cut.embed {n} : Cut n → Bits n → Bits (n + 1)
  | .first rhs, x => Fin.cons (rhs.eval x) x
  | .later p, x => Fin.cons (x 0) (p.embed (Fin.tail x))

def Cut.aff {n} : Cut n → Aff (n + 1) → Meter (Aff n)
  | .first rhs, .cons s a => mix false true s a rhs
  | .later p, .cons s a =>
    let t := p.aff a
    ⟨.cons s t.value, t.work + 1⟩

theorem Cut.aff_eval {n} (p : Cut n) (a : Aff (n + 1)) (x : Bits n) :
    (p.aff a).value.eval x = a.eval (p.embed x) := by
  induction p with
  | first rhs =>
    cases a with
    | cons s a =>
      simp only [aff, embed, Aff.eval, mix_eval, Fin.cons_zero, Fin.tail_cons]
      generalize a.eval x = A
      generalize rhs.eval x = B
      decide +revert
  | later p ih => cases a; simp [aff, embed, Aff.eval, ih]

def Cut.quad {n} : Cut n → Quad (n + 1) → Meter (Quad n)
  | .first rhs, .row a q =>
    let prod := product rhs a
    let sum := add prod.value q
    ⟨sum.value, prod.work + sum.work + 1⟩
  | .later p, .row a q =>
    let l := p.aff a
    let r := p.quad q
    ⟨.row l.value r.value, l.work + r.work + 1⟩

theorem Cut.quad_eval {n} (p : Cut n) (q : Quad (n + 1)) (x : Bits n) :
    (p.quad q).value.eval x = q.eval (p.embed x) := by
  induction p with
  | first rhs => cases q; simp [quad, embed, Quad.eval, add_eval, product_eval]
  | later p ih => cases q; simp [quad, embed, Quad.eval, aff_eval, ih]

inductive Shape : ℕ → Type where
  | constant {n} (b : Bool) : Shape n
  | cut {n} (p : Cut n) : Shape (n + 1)
  deriving Repr

def Shape.lift {n} : Shape n → Shape (n + 1)
  | .constant b => .constant b
  | .cut p => .cut (.later p)

def classify {n} : Aff n → Meter (Shape n)
  | .base b => ⟨.constant b, 1⟩
  | .cons true a => ⟨.cut (.first a), 1⟩
  | .cons false a =>
    let r := classify a
    ⟨r.value.lift, r.work + 1⟩

private theorem sum_heads {n : ℕ} (f : Bits (n + 1) → ℤ) :
    ∑ x, f x = (∑ x : Bits n, f (Fin.cons false x)) + ∑ x : Bits n, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  exact add_comm _ _

noncomputable def Shape.sum {n} : Shape n → (Bits n → ℤ) → ℤ
  | .constant true, _ => 0
  | .constant false, g => ∑ x, g x
  | .cut p, g => ∑ x, g (p.embed x)

private theorem lift_sum {n} (s : Shape n) (g : Bits (n + 1) → ℤ) :
    s.lift.sum g = s.sum (fun x => g (Fin.cons false x)) + s.sum (fun x => g (Fin.cons true x)) := by
  cases s with
  | constant b => cases b <;> simp [Shape.lift, Shape.sum, sum_heads g]
  | cut p => rw [Shape.lift, Shape.sum, sum_heads]; simp [Shape.sum, Cut.embed]

theorem classify_correct {n} (a : Aff n) (g : Bits n → ℤ) :
    (classify a).value.sum g = ∑ x, if a.eval x then 0 else g x := by
  induction a with
  | base b => cases b <;> simp [classify, Shape.sum, Aff.eval]
  | cons s a ih =>
    cases s with
    | false =>
      rw [sum_heads]
      simp [classify, lift_sum, ih, Aff.eval]
    | true =>
      rw [sum_heads]
      simp only [classify, Shape.sum, Cut.embed, Aff.eval, Fin.cons_zero, Fin.tail_cons]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases h : a.eval x <;> simp [h]

noncomputable def gap {n} (q : Quad n) : ℤ := ∑ x, sign (q.eval x)

private theorem gap_row {n} (a : Aff n) (q : Quad n) :
    gap (.row a q) = 2 * (classify a).value.sum (fun x => sign (q.eval x)) := by
  rw [classify_correct, gap, sum_heads, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Quad.eval, Fin.cons_zero, Fin.tail_cons]
  cases ha : a.eval x <;> cases hq : q.eval x <;> decide

inductive Answer where
  | zero
  | power (negative : Bool) (exponent : ℕ)
  deriving DecidableEq, Repr

def Answer.toInt : Answer → ℤ
  | .zero => 0
  | .power b k => sign b * 2 ^ k

def Answer.twice : Answer → Answer
  | .zero => .zero
  | .power b k => .power b (k + 1)

theorem Answer.twice_value (r : Answer) : r.twice.toInt = 2 * r.toInt := by
  cases r with
  | zero => rfl
  | power b k => simp only [twice, toInt, pow_succ]; ring

def Shape.next {n} : Shape n → Quad n → (∀ {m}, Quad m → Meter Answer) → Meter Answer
  | .constant true, _, _ => ⟨.zero, 1⟩
  | .constant false, q, recurse =>
    let r := recurse q
    ⟨r.value.twice, r.work + 1⟩
  | .cut p, q, recurse =>
    let sub := p.quad q
    let r := recurse sub.value
    ⟨r.value.twice, sub.work + r.work + 1⟩

def run : ℕ → {n : ℕ} → Quad n → Meter Answer
  | _, 0, .base b => ⟨.power b 0, 1⟩
  | 0, _ + 1, .row _ _ => ⟨.zero, 1⟩
  | fuel + 1, _ + 1, .row a q =>
    let sh := classify a
    let next := sh.value.next q (run fuel)
    ⟨next.value, sh.work + next.work + 1⟩

def solve {n} (q : Quad n) : Answer := (run n q).value

private theorem next_correct {n} (s : Shape n) (q : Quad n) (recurse : ∀ {m}, Quad m → Meter Answer)
    (ih : ∀ {m}, m ≤ n → ∀ r : Quad m, (recurse r).value.toInt = gap r) :
    (s.next q recurse).value.toInt = 2 * s.sum (fun x => sign (q.eval x)) := by
  cases s with
  | constant b =>
    cases b with
    | false => rw [Shape.next, Answer.twice_value, ih le_rfl]; rfl
    | true => rfl
  | cut p => simp [Shape.next, Shape.sum, Answer.twice_value, ih (Nat.le_succ _), gap, Cut.quad_eval]

theorem run_correct {n} (fuel : ℕ) (q : Quad n) (enough : n ≤ fuel) :
    (run fuel q).value.toInt = gap q := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    cases q
    simp [run, Answer.toInt, gap, Quad.eval, Fintype.card_fun]
  | succ fuel ih =>
    cases q with
    | base b => simp [run, Answer.toInt, gap, Quad.eval, Fintype.card_fun]
    | row a q =>
      rw [gap_row]
      exact next_correct _ _ _ (fun h r => ih r (by omega))

theorem solve_correct {n} (q : Quad n) : (solve q).toInt = gap q := run_correct n q le_rfl

def constant : (n : ℕ) → Bool → Meter (Aff n)
  | 0, b => ⟨.base b, 1⟩
  | n + 1, b =>
    let a := constant n b
    ⟨.cons false a.value, a.work + 1⟩

theorem constant_eval (n : ℕ) (b : Bool) (x : Bits n) : (constant n b).value.eval x = b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constant, Aff.eval, ih]

def basis : (n : ℕ) → Fin n → Meter (Aff n)
  | 0, i => i.elim0
  | n + 1, ⟨0, _⟩ =>
    let a := constant n false
    ⟨.cons true a.value, a.work + 1⟩
  | n + 1, ⟨j + 1, hj⟩ =>
    let a := basis n ⟨j, by omega⟩
    ⟨.cons false a.value, a.work + 1⟩

theorem basis_eval (n : ℕ) (i : Fin n) (x : Bits n) : (basis n i).value.eval x = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rcases i with ⟨j, hj⟩
    cases j with
    | zero => simp [basis, Aff.eval, constant_eval]
    | succ j => simp [basis, Aff.eval, ih, Fin.tail]

def constantQuad (n : ℕ) (b : Bool) : Meter (Quad n) :=
  let a := constant n b
  let q := product a.value a.value
  ⟨q.value, a.work + q.work + 1⟩

theorem constantQuad_eval (n : ℕ) (b : Bool) (x : Bits n) :
    (constantQuad n b).value.eval x = b := by simp [constantQuad, product_eval, constant_eval]

inductive Term (n : ℕ) where
  | one
  | linear (i : Fin n)
  | pair (i j : Fin n)
  deriving DecidableEq, Repr

def Term.eval {n} : Term n → Bits n → Bool
  | .one, _ => true
  | .linear i, x => x i
  | .pair i j, x => x i && x j

def Term.compile {n} : Term n → Meter (Quad n)
  | .one => constantQuad n true
  | .linear i =>
    let a := basis n i
    let q := product a.value a.value
    ⟨q.value, a.work + q.work + 1⟩
  | .pair i j =>
    let a := basis n i
    let b := basis n j
    let q := product a.value b.value
    ⟨q.value, a.work + b.work + q.work + 1⟩

theorem Term.compile_eval {n} (t : Term n) (x : Bits n) : t.compile.value.eval x = t.eval x := by
  cases t <;> simp [compile, eval, constantQuad_eval, basis_eval, product_eval]

def load {n} : List (Term n) → Meter (Quad n)
  | [] => constantQuad n false
  | t :: ts =>
    let q := t.compile
    let r := load ts
    let z := add q.value r.value
    ⟨z.value, q.work + r.work + z.work + 1⟩

def fromTerms {n} (ts : List (Term n)) : Quad n := (load ts).value

theorem fromTerms_eval {n} (ts : List (Term n)) (x : Bits n) :
    (fromTerms ts).eval x = ts.foldr (fun t b => (t.eval x).xor b) false := by
  induction ts with
  | nil => simp [fromTerms, load, constantQuad_eval]
  | cons t ts ih =>
    change (add t.compile.value (fromTerms ts)).value.eval x = _
    simp [add_eval, Term.compile_eval, ih]

/-- End-to-end counter charges sparse conversion and elimination. -/
def evaluate {n} (ts : List (Term n)) : Meter Answer :=
  let dense := load ts
  let r := run n dense.value
  ⟨r.value, dense.work + r.work + 1⟩

theorem evaluate_correct {n} (ts : List (Term n)) :
    (evaluate ts).value.toInt = ∑ x : Bits n, sign (ts.foldr (fun t b => (t.eval x).xor b) false) := by
  change (solve (fromTerms ts)).toInt = _
  simp [solve_correct, gap, fromTerms_eval]

end PhysicalPnp.QuadraticPhase
