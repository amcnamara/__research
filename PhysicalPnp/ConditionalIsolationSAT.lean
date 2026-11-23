import PhysicalPnp.ConditionalIsolationCore
import PhysicalPnp.WitnessIsolation

/-! A strict first-branch comparison for two affine filters encodes CNF satisfiability. -/

namespace PhysicalPnp.ConditionalIsolation.SAT

open Std.Sat

abbrev Var (n : ℕ) := Bool ⊕ Fin n

def assign {n : ℕ} (tag mode : Bool) (a : Bits n) : Var n → Bool :=
  Sum.elim (fun b => if b then mode else tag) a

theorem assign_complete {n : ℕ} (v : Var n → Bool) :
    assign (v (.inl false)) (v (.inl true)) (v ∘ Sum.inr) = v := by
  funext i
  rcases i with (_ | _) | _ <;> rfl

def clear (n : ℕ) : CNF (Fin n) := List.ofFn (fun i => [(i,false)])

private theorem clear_eval {n : ℕ} (a : Bits n) : (clear n).eval a = decide (a = fun _ => false) := by
  apply Bool.eq_iff_iff.mpr
  simp [clear, CNF.eval, CNF.Clause.eval, List.all_eq_true, List.mem_ofFn, funext_iff]

/-- Each clause receives the single literal that disables it when mode differs from the requested bit. -/
def guarded {n : ℕ} (b : Bool) (f : CNF (Var n)) : CNF (Var n) :=
  f.map (fun c => (Sum.inl true, !b) :: c)

private theorem guard_eval {n : ℕ} (b tag mode : Bool) (a : Bits n) (f : CNF (Var n)) :
    (guarded b f).eval (assign tag mode a) = if mode = b then f.eval (assign tag mode a) else true := by
  induction f with
  | nil => simp [guarded]
  | cons c f ih =>
    simp only [guarded, List.map_cons, CNF.eval_cons] at ih ⊢
    rw [ih]
    cases b <;> cases mode <;> simp [CNF.Clause.eval, assign]

/-- With mode zero the payload is all zero and both tags occur. Mode one allows the source models
under tag zero. Each satisfying assignment contributes one additional survivor. -/
def gadget {n : ℕ} (f : CNF (Fin n)) : CNF (Var n) :=
  guarded false ((clear n).relabel Sum.inr) ++ guarded true ([[(Sum.inl false,false)]] ++ f.relabel Sum.inr)

def neutral (n : ℕ) : CNF (Var n) := [[(Sum.inl true,false)]] ++ (clear n).relabel Sum.inr

def bias (n : ℕ) : CNF (Var n) := [[(Sum.inl false,false)]] ++ neutral n

private theorem data_bits {n : ℕ} (tag m : Bool) (a : Bits n) : assign tag m a ∘ Sum.inr = a := rfl

private theorem unit_eval {n : ℕ} (p tag m : Bool) (a : Bits n) :
    CNF.eval (assign tag m a) [[(Sum.inl p,false)]] = !(if p then m else tag) := by
  cases p <;> simp [CNF.eval, CNF.Clause.eval, assign]

theorem gadget_eval {n : ℕ} (f : CNF (Fin n)) (tag mode : Bool) (a : Bits n) :
    (gadget f).eval (assign tag mode a) =
      if mode then (!tag && f.eval a) else decide (a = fun _ => false) := by
  simp only [gadget, CNF.eval_append, guard_eval, CNF.eval_relabel, unit_eval, data_bits, clear_eval]
  cases mode <;> simp

theorem neutral_eval {n : ℕ} (tag mode : Bool) (a : Bits n) :
    (neutral n).eval (assign tag mode a) = (!mode && decide (a = fun _ => false)) := by
  simp only [neutral, CNF.eval_append, CNF.eval_relabel, unit_eval, data_bits, clear_eval, if_true]

theorem bias_eval {n : ℕ} (tag mode : Bool) (a : Bits n) :
    (bias n).eval (assign tag mode a) = (!tag && (!mode && decide (a = fun _ => false))) := by
  simp only [bias, CNF.eval_append, unit_eval, neutral_eval, Bool.false_eq_true, if_false]

def literalCount {α : Type} (f : CNF α) := (f.map List.length).sum

private theorem guard_size {n : ℕ} (b : Bool) (f : CNF (Var n)) :
    literalCount (guarded b f) = literalCount f + f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change ((c.length+1) + literalCount (guarded b f)) = (c.length + literalCount f) + (f.length+1)
    rw [ih]
    omega

private theorem relabel_size {α β : Type} (f : CNF α) (r : α → β) :
    literalCount (f.relabel r) = literalCount f := by
  simp [literalCount, CNF.relabel, CNF.Clause.relabel, List.map_map, Function.comp_def]

theorem gadget_size {n : ℕ} (f : CNF (Fin n)) :
    (gadget f).length = f.length + n + 1 ∧ literalCount (gadget f) = literalCount f + f.length + 2*n + 2 := by
  have append (p q : CNF (Var n)) : literalCount (p ++ q) = literalCount p + literalCount q := by
    simp [literalCount]
  have cl : literalCount (clear n) = n := by
    simp [literalCount, clear, List.map_ofFn, Function.comp_def, List.ofFn_const]
  constructor
  · simp [gadget, guarded, CNF.relabel, clear]
    omega
  · rw [gadget, append, guard_size, guard_size, append, relabel_size, relabel_size, cl]
    simp only [List.length_append, List.length_cons, List.length_nil, CNF.relabel, List.length_map,
      clear, List.length_ofFn]
    change _ + ((1 + literalCount f) + (1 + f.length)) = _
    omega

def modelCount {n : ℕ} (f : CNF (Fin n)) : ℕ := (Finset.univ.filter (fun a => f.eval a)).card

/-- The affine seed selects tag b. Summation ranges over every choice of the other witness bits. -/
def tagCount {n : ℕ} (f : CNF (Var n)) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun p : Bool × Bits n => f.eval (assign b p.1 p.2))).card

def tagSeed (n : ℕ) (b : Bool) : WitnessIsolation.Seed (n+2) 1 :=
  (fun i _ => if i = 0 then 1 else 0, fun _ => if b then 1 else 0)

theorem tagSeed_survival {n : ℕ} (b tag mode : Bool) (a : Bits n) :
    WitnessIsolation.hash (tagSeed n b) (WitnessIsolation.fromBits (Fin.cons tag (Fin.cons mode a))) = 0 ↔
      tag = b := by
  simp only [WitnessIsolation.hash, tagSeed, funext_iff, Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
  cases b <;> cases tag <;> simp [WitnessIsolation.fromBits]
  decide

private theorem count_split {n : ℕ} (f : CNF (Var n)) (b : Bool) :
    tagCount f b = (Finset.univ.filter (fun a => f.eval (assign b true a))).card +
      (Finset.univ.filter (fun a => f.eval (assign b false a))).card := by
  simp only [tagCount, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]

@[simp] private theorem zero_count (n : ℕ) :
    (Finset.univ.filter (fun a : Bits n => a = fun _ => false)).card = 1 := by
  have h : Finset.univ.filter (fun a : Bits n => a = fun _ => false) = {fun _ => false} := by
    ext v
    simp
  rw [h, Finset.card_singleton]

theorem gadget_counts {n : ℕ} (f : CNF (Fin n)) (b : Bool) :
    tagCount (gadget f) b = if b then 1 else modelCount f + 1 := by
  rw [count_split]
  cases b <;> simp [gadget_eval, modelCount]

theorem bias_counts (n : ℕ) (b : Bool) : tagCount (bias n) b = if b then 0 else 1 := by
  rw [count_split]
  cases b <;> simp [bias_eval]

theorem neutral_counts (n : ℕ) (b : Bool) : tagCount (neutral n) b = 1 := by
  rw [count_split]
  simp [neutral_eval]

/-- Four public inputs are the four two-bit words. The first two use the same source formula. -/
def publicFormula {n : ℕ} (f : CNF (Fin n)) : Bool × Bool → CNF (Var n)
  | (false, _) => gadget f
  | (true, false) => bias n
  | (true, true) => neutral n

theorem all_public_sat {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) :
    ∃ v, (publicFormula f x).eval v = true := by
  refine ⟨assign false false (fun _ => false), ?_⟩
  rcases x with ⟨_ | _,_ | _⟩ <;> simp [publicFormula, gadget_eval, neutral_eval, bias_eval]

def good {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) (z : Bits 1) : Bool :=
  decide (tagCount (publicFormula f x) (z 0) = 1)

private theorem good_at {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) (z : Bits 1) :
    good f x z = (if x.1 then x.2 || !(z 0) else z 0 || decide (modelCount f = 0)) := by
  rcases x with ⟨_ | _,_ | _⟩ <;> cases b : z 0 <;>
    simp [good, publicFormula, gadget_counts, bias_counts, neutral_counts, b]

private theorem ones (a : Bits 1 → ℕ) : mass a = a (fun _ => false) + a (fun _ => true) := by
  rw [mass_split]
  simp only [mass, Fintype.sum_unique]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

private theorem miss_count {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) :
    misses (good f) x = if x.1 then (if x.2 then 0 else 1) else (if modelCount f = 0 then 0 else 1) := by
  rw [misses, Finset.card_filter]
  change mass _ = _
  rw [ones]
  rcases x with ⟨_ | _,_ | _⟩ <;> by_cases h : modelCount f = 0 <;> simp [good_at, h]

theorem half_density {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) :
    2 ^ 1 ≤ 2 * (Finset.univ.filter (fun z => good f x z = true)).card := by
  rw [Finset.card_filter]
  change 2 ^ 1 ≤ 2 * mass _
  rw [ones]
  rcases x with ⟨_ | _,_ | _⟩ <;> by_cases h : modelCount f = 0 <;> simp [good_at, h]

/-- These are exact continuation masses at the first bit for every positive table length t+1. -/
theorem first_masses {n : ℕ} (f : CNF (Fin n)) (t : ℕ) (z : Bits 1) :
    rowLoss (good f) t Finset.univ z = if z 0 then 1 else if modelCount f = 0 then 0 else 2 := by
  simp only [rowLoss, potential, remain, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, good_at, miss_count]
  cases b : z 0 <;> by_cases zero : modelCount f = 0 <;> simp [b, zero]

theorem strict_comparison {n : ℕ} (f : CNF (Fin n)) (t : ℕ) :
    rowLoss (good f) t Finset.univ (fun _ => false) ≠ rowLoss (good f) t Finset.univ (fun _ => true) := by
  by_cases zero : modelCount f = 0 <;> simp [first_masses, zero]

theorem modelCount_pos {n : ℕ} (f : CNF (Fin n)) :
    0 < modelCount f ↔ ∃ a, f.eval a = true := by simp [modelCount, Finset.card_pos, Finset.Nonempty]

/-- Any branch preserving the conditional-expectation invariant must give the SAT answer.
The cardinality promise and the list of public inputs are constant throughout this reduction. -/
theorem nonincrease_iff_sat {n : ℕ} (f : CNF (Fin n)) (t : ℕ) (b : Bool) :
    (2 * rowLoss (good f) t Finset.univ (fun _ => b) ≤
      rowLoss (good f) t Finset.univ (fun _ => false) + rowLoss (good f) t Finset.univ (fun _ => true)) ↔
      (b = true ↔ ∃ a, f.eval a = true) := by
  rw [← modelCount_pos]
  by_cases zero : modelCount f = 0 <;> cases b <;> simp [first_masses, zero, Nat.pos_iff_ne_zero]

/-- Strict minimization of the exact loss at the first step already decides the supplied SAT instance. -/
theorem first_bit_sat {n : ℕ} (f : CNF (Fin n)) (t : ℕ) :
    firstBit (rowLoss (good f) t Finset.univ) = true ↔ ∃ a, f.eval a = true := by
  rw [← modelCount_pos]
  by_cases zero : modelCount f = 0 <;> simp [firstBit, mass, first_masses, Nat.pos_iff_ne_zero, zero]

theorem rows_first_bit_sat {n : ℕ} (f : CNF (Fin n)) (t : ℕ) :
    ((rows (good f) (t+1) Finset.univ).get ⟨0, by simp⟩) 0 = true ↔ ∃ a, f.eval a = true := by
  simpa only [rows, List.get_cons_zero, choose, Fin.cons_zero] using first_bit_sat f t

theorem six_rows_cover {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) :
    ∃ z ∈ rows (good f) 6 Finset.univ, good f x z = true :=
  rows_cover (good f) Finset.univ (by decide : 0 < 2) (fun y _ => half_density f y)
    (by decide : (Finset.univ : Finset (Bool × Bool)).card < 2^3) x (Finset.mem_univ x)

/-- The same two prescribed seeds cover every gadget input for every source CNF. -/
theorem fixed_pair_covers {n : ℕ} (f : CNF (Fin n)) (x : Bool × Bool) :
    ∃ z ∈ ([fun _ : Fin 1 => false, fun _ => true] : List (Bits 1)), good f x z = true := by
  rcases x with ⟨_ | _,_ | _⟩
  · exact ⟨fun _ => true, by simp, by simp [good_at]⟩
  · exact ⟨fun _ => true, by simp, by simp [good_at]⟩
  · exact ⟨fun _ => false, by simp, by simp [good_at]⟩
  · exact ⟨fun _ => false, by simp, by simp [good_at]⟩

example :
    let yes : CNF (Fin 1) := [[(0,true)]]
    let no : CNF (Fin 1) := [[(0,true)],[(0,false)]]
    firstBit (rowLoss (good yes) 5 Finset.univ) = true ∧
      firstBit (rowLoss (good no) 5 Finset.univ) = false := by decide

end PhysicalPnp.ConditionalIsolation.SAT
