import PhysicalPnp.CubicEncodingPhase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Compiling an acyclic Boolean gate list to a sparse cubic phase. -/

namespace PhysicalPnp.CubicEncoding

inductive Atom (α : Type*) where
  | const (b : Bool)
  | lit (i : α) (positive : Bool)
  deriving DecidableEq

namespace Atom

def read {α} : Atom α → (α → Bool) → Bool
  | .const b, _ => b
  | .lit i pos, a => a i == pos

def map {α β} (f : α → β) : Atom α → Atom β
  | .const b => .const b
  | .lit i pos => .lit (f i) pos

@[simp] theorem read_map {α β} (f : α → β) (x : Atom α) (a : β → Bool) :
    (x.map f).read a = x.read (a ∘ f) := by cases x <;> rfl

def polynomial {α} : Atom α → Phase α
  | .const false => []
  | .const true => [[]]
  | .lit i true => [[i]]
  | .lit i false => [[], [i]]

@[simp] theorem eval_polynomial {α} (x : Atom α) (a : α → Bool) :
    eval x.polynomial a = x.read a := by
  cases x with
  | const b => cases b <;> rfl
  | lit i pos => cases pos <;> cases h : a i <;> simp [polynomial, read, h]

theorem size {α} (x : Atom α) : x.polynomial.length ≤ 2 ∧ degreeLE x.polynomial 1 := by
  cases x with
  | const b => cases b <;> simp [polynomial, degreeLE]
  | lit _ b => cases b <;> simp [polynomial, degreeLE]

end Atom

inductive Op where | conj | disj deriving DecidableEq

def Op.read : Op → Bool → Bool → Bool
  | .conj, x, y => x && y
  | .disj, x, y => x || y

private def prefixTerms {α} (m : List α) (p : Phase α) : Phase α := p.map (m ++ ·)

private theorem eval_prefix {α} (m : List α) (p : Phase α) (a : α → Bool) :
    eval (prefixTerms m p) a = (m.all a && eval p a) := by
  induction p with
  | nil => simp [prefixTerms]
  | cons h p ih =>
    change xor ((m++h).all a) (eval (prefixTerms m p) a) = _
    rw [List.all_append, ih, eval_cons]
    cases m.all a <;> simp

private def multiply {α} (p q : Phase α) : Phase α := p.flatMap fun m => prefixTerms m q

private theorem eval_multiply {α} (p q : Phase α) (a : α → Bool) :
    eval (multiply p q) a = (eval p a && eval q a) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change eval (prefixTerms h q ++ multiply p q) a = _
    rw [eval_append, eval_prefix, ih, eval_cons]
    cases eval q a <;> simp

private def opPoly {α} (op : Op) (x y : Atom α) : Phase α :=
  let product := multiply x.polynomial y.polynomial
  match op with
  | .conj => product
  | .disj => x.polynomial ++ y.polynomial ++ product

private theorem eval_op {α} (op : Op) (x y : Atom α) (a : α → Bool) :
    eval (opPoly op x y) a = op.read (x.read a) (y.read a) := by
  cases op <;> simp only [opPoly, eval_append, eval_multiply, Atom.eval_polynomial, Op.read]
  cases x.read a <;> cases y.read a <;> rfl

private theorem op_size {α} (op : Op) (x y : Atom α) :
    (opPoly op x y).length ≤ 8 ∧ degreeLE (opPoly op x y) 2 := by
  rcases x with ⟨(_|_)⟩ | ⟨i, (_|_)⟩ <;> rcases y with ⟨(_|_)⟩ | ⟨j, (_|_)⟩ <;>
    cases op <;> simp [opPoly, multiply, prefixTerms, Atom.polynomial, degreeLE]

private theorem op_relabel {α β} (j : α → β) (op : Op) (x y : Atom α) :
    opPoly op (x.map j) (y.map j) = relabel j (opPoly op x y) := by
  rcases x with ⟨(_|_)⟩ | ⟨i, (_|_)⟩ <;> rcases y with ⟨(_|_)⟩ | ⟨k, (_|_)⟩ <;>
    cases op <;> rfl

/-- The next gate may use any original variable or previously computed output.
A gate adds its output register at the end of the current register vector. -/
inductive Program : ℕ → Type
  | output {n} (x : Atom (Fin n)) : Program n
  | gate {n} (op : Op) (x y : Atom (Fin n)) (rest : Program (n+1)) : Program n

namespace Program

def run {n} : Program n → (Fin n → Bool) → Bool
  | .output x, a => x.read a
  | .gate op x y rest, a => rest.run (Fin.snoc a (op.read (x.read a) (y.read a)))

def gates {n} : Program n → ℕ
  | .output _ => 0
  | .gate _ _ _ rest => rest.gates + 1

def width {n} : Program n → ℕ
  | .output _ => n+1
  | .gate _ _ _ rest => rest.width+1

theorem width_eq {n} (P : Program n) : P.width = n + 2*P.gates + 1 := by
  induction P with
  | output => simp [width, gates]
  | gate op x y rest ih => simp [width, gates, ih]; omega

def input {n} : (P : Program n) → Fin n → Fin P.width
  | .output _ => Fin.castSucc
  | .gate _ _ _ rest => Fin.castSucc ∘ rest.input ∘ Fin.castSucc

@[simp] theorem input_val {n} (P : Program n) (i : Fin n) : (P.input i).val = i.val := by
  induction P with
  | output => rfl
  | gate _ _ _ rest ih => exact ih i.castSucc

private def gateTerms {α} (m u : α) (op : Op) (x y : Atom α) : Phase α :=
  prefixTerms [m] ([[u]] ++ opPoly op x y)

private def pinTerms {α} (m : α) (out : Atom α) : Phase α :=
  prefixTerms [m] ([[]] ++ out.polynomial)

private theorem eval_gate {α} (m u : α) (op : Op) (x y : Atom α) (a : α → Bool) :
    eval (gateTerms m u op x y) a = (a m && xor (a u) (op.read (x.read a) (y.read a))) := by
  simp [gateTerms, eval_prefix, eval_append, eval_op]

private theorem eval_pin {α} (m : α) (out : Atom α) (a : α → Bool) :
    eval (pinTerms m out) a = (a m && !(out.read a)) := by
  simp [pinTerms, eval_prefix, eval_append]

/-- Every gate contributes a multiplier times its output equation. The last
output constraint has a separate multiplier and demands value one. -/
def phase {n} : (P : Program n) → Phase (Fin P.width)
  | .output x => pinTerms (Fin.last n) (x.map Fin.castSucc)
  | .gate op x y rest =>
    let includeInput := Fin.castSucc ∘ rest.input ∘ Fin.castSucc
    relabel Fin.castSucc rest.phase ++
      gateTerms (Fin.last rest.width) (Fin.castSucc (rest.input (Fin.last n)))
        op (x.map includeInput) (y.map includeInput)

private theorem prefixed_degree {α} (m : α) (p : Phase α) (d : ℕ) (h : degreeLE p d) :
    degreeLE (prefixTerms [m] p) (d+1) := by
  intro term ht
  change term ∈ p.map ([m] ++ ·) at ht
  obtain ⟨t, member, rfl⟩ := List.mem_map.mp ht
  simpa using Nat.succ_le_succ (h t member)

theorem phase_bounds {n} (P : Program n) :
    P.phase.length ≤ 9*P.gates+3 ∧ degreeLE P.phase 3 := by
  induction P with
  | @output n out =>
    have h := (out.map Fin.castSucc).size
    constructor
    · simpa [phase, pinTerms, prefixTerms, gates] using Nat.succ_le_succ h.1
    · refine fun m hm => (prefixed_degree _ _ 1 ?_ m hm).trans (by decide)
      intro t ht
      simp only [List.singleton_append, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · exact h.2 t ht
  | @gate n op x y rest ih =>
    let j := Fin.castSucc ∘ rest.input ∘ Fin.castSucc
    have h := op_size op (x.map j) (y.map j)
    constructor
    · simp only [phase, gateTerms, prefixTerms, relabel, List.length_append, List.length_map,
        List.length_cons, List.length_nil, gates]
      change rest.phase.length + (1 + (opPoly op (x.map j) (y.map j)).length) ≤ _
      omega
    · intro m hm
      obtain hm | hm := List.mem_append.mp hm
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        simpa using ih.2 t ht
      · apply prefixed_degree _ _ 2 _ m hm
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simp
        · exact h.2 t ht

private theorem atom_relabel {α β} (j : α → β) (x : Atom α) :
    (x.map j).polynomial = relabel j x.polynomial := by
  rcases x with ⟨(_|_)⟩ | ⟨i, (_|_)⟩ <;> rfl

private theorem in_relabel {α β} {j : α → β} {p : Phase α} {t : List β}
    (ht : t ∈ relabel j p) {b : β} (hb : b ∈ t) : ∃ i, j i = b := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, _, eq⟩ := List.mem_map.mp hb
  exact ⟨i, eq⟩

/-- Every term starts with exactly one multiplier. Its remaining factors are
drawn from the contiguous data block of original and computed gate values. -/
theorem phase_layout {n} (P : Program n) :
    ∀ t ∈ P.phase, ∃ m tail, t = m::tail ∧ n+P.gates ≤ m.val ∧
      ∀ i ∈ tail, i.val < n+P.gates := by
  induction P with
  | @output n x =>
    intro t ht
    change t ∈ ([[]] ++ (x.map Fin.castSucc).polynomial).map ([Fin.last n] ++ ·) at ht
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp ht
    refine ⟨_, u, rfl, by simp [gates], ?_⟩
    intro i hi
    rcases List.mem_cons.mp inside with rfl | inside
    · simp at hi
    · rw [atom_relabel] at inside
      obtain ⟨v, rfl⟩ := in_relabel inside hi
      simp [gates]
  | @gate n op x y rest ih =>
    let j := Fin.castSucc ∘ rest.input ∘ Fin.castSucc
    intro t ht
    obtain inherited | fresh := List.mem_append.mp ht
    · obtain ⟨u, member, rfl⟩ := List.mem_map.mp inherited
      obtain ⟨m, tail, rfl, hm, hs⟩ := ih u member
      refine ⟨m.castSucc, tail.map Fin.castSucc, rfl, ?_, ?_⟩
      · change n+(rest.gates+1) ≤ m.val
        omega
      · intro i hi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
        change k.val < n+(rest.gates+1)
        have := hs k hk
        omega
    · change t ∈ ([[(rest.input (Fin.last n)).castSucc]] ++ opPoly op (x.map j) (y.map j)).map
        ([Fin.last rest.width] ++ ·) at fresh
      obtain ⟨u, inside, rfl⟩ := List.mem_map.mp fresh
      refine ⟨_, u, rfl, ?_, ?_⟩
      · change n+(rest.gates+1) ≤ rest.width
        rw [rest.width_eq]
        omega
      · intro i hi
        rcases List.mem_cons.mp inside with rfl | inside
        · obtain rfl := List.mem_singleton.mp hi
          simp [gates]
        · rw [op_relabel] at inside
          obtain ⟨v, rfl⟩ := in_relabel inside hi
          change (rest.input v.castSucc).val < n+(rest.gates+1)
          rw [input_val]
          change v.val < n+(rest.gates+1)
          omega

private theorem sum_last {n : ℕ} (f : (Fin (n+1) → Bool) → ℤ) :
    ∑ a, f a = ∑ a : Fin n → Bool, (f (Fin.snoc a false) + f (Fin.snoc a true)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib]
  exact add_comm _ _

private theorem pin_pair (w : ℤ) (value : Bool) :
    w*sign (false && !value) + w*sign (true && !value) = 2*(if value then w else 0) := by
  cases value <;> simp [sign]
  ring

private theorem gate_pair (w : ℤ) (tail value expected : Bool) :
    w*sign (xor tail (false && xor value expected)) +
    w*sign (xor tail (true && xor value expected)) =
      2*((if value = expected then w else 0)*sign tail) := by
  cases tail <;> cases value <;> cases expected <;> simp [sign] <;> ring

private def extendWeight {n} (op : Op) (x y : Atom (Fin n)) (w : (Fin n → Bool) → ℤ)
    (a : Fin (n+1) → Bool) : ℤ :=
  let prev := a ∘ Fin.castSucc
  if a (Fin.last n) = op.read (x.read prev) (y.read prev) then w prev else 0

/-- Of the two possible new gate values, exactly its computed output retains
the incoming weight, including when one of the inputs is a negated literal. -/
private theorem sum_extensions {n} (op : Op) (x y : Atom (Fin n)) (w : (Fin n → Bool) → ℤ)
    (tail : (Fin (n+1) → Bool) → Bool) :
    (∑ a, if tail a then extendWeight op x y w a else 0) =
      ∑ a, if tail (Fin.snoc a (op.read (x.read a) (y.read a))) then w a else 0 := by
  rw [sum_last]
  apply Finset.sum_congr rfl
  intro a _
  cases v : op.read (x.read a) (y.read a) <;>
    simp [extendWeight, Fin.snoc_comp_castSucc, v]

/-- Eliminating all multipliers keeps the unique consistent extension of
each accepting input, weighted here by an arbitrary integer function. -/
theorem weighted_sum {n} (P : Program n) (w : (Fin n → Bool) → ℤ) :
    (∑ a, w (a ∘ P.input) * sign (eval P.phase a)) =
      2^(P.gates+1) * ∑ a, if P.run a then w a else 0 := by
  induction P with
  | @output n x =>
    refine (sum_last (n := n) (fun a => w (a ∘ (output x).input) * sign (eval (output x).phase a))).trans ?_
    simp only [gates, zero_add, pow_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [input, phase, eval_pin, Atom.read_map, Fin.snoc_comp_castSucc, Fin.snoc_last,
      run] using pin_pair (w a) (x.read a)
  | @gate n op x y rest ih =>
    calc
      _ = 2 * ∑ a, extendWeight op x y w (a ∘ rest.input) * sign (eval rest.phase a) := by
        refine (sum_last (n := rest.width) (fun a => w (a ∘ (gate op x y rest).input) *
          sign (eval (gate op x y rest).phase a))).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simpa only [phase, input, eval_append, eval_gate, eval_relabel, Atom.read_map,
          Fin.snoc_comp_castSucc, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc,
          extendWeight] using gate_pair (w fun i => a (rest.input i.castSucc))
            (eval rest.phase a) (a (rest.input (Fin.last n)))
            (op.read (x.read fun i => a (rest.input i.castSucc))
                     (y.read fun i => a (rest.input i.castSucc)))
      _ = _ := by
        rw [ih, sum_extensions, gates, pow_succ (2 : ℤ) (rest.gates+1)]
        simp only [run]
        ring

theorem gap_eq {n} (P : Program n) :
    gap P.phase = 2^(P.gates+1) * (Fintype.card {a : Fin n → Bool // P.run a = true} : ℤ) := by
  simpa [gap, Fintype.card_subtype] using P.weighted_sum (fun _ => 1)

end Program

end PhysicalPnp.CubicEncoding
