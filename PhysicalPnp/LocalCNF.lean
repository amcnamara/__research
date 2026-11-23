import PhysicalPnp.Locality
import Std.Sat.CNF.Relabel
import Mathlib.Data.List.OfFn

/-! Local four-literal transition clauses for a finite observation cone. -/

namespace PhysicalPnp.LocalCNF

open Std.Sat

/-- Conjoin an explicitly indexed finite collection of CNFs. -/
def each {n : ℕ} (f : Fin n → CNF α) : CNF α := (List.ofFn f).flatten

@[simp] theorem eval_each {n : ℕ} (f : Fin n → CNF α) (a : α → Bool) :
    (each f).eval a = true ↔ ∀ i, (f i).eval a = true := by
  simp [each, CNF.eval, List.forall_mem_ofFn_iff]

/-- Count one record per clause header and one per literal. -/
def records (f : CNF α) : ℕ := (f.map fun c => 1 + c.length).sum

@[simp] theorem records_append (f g : CNF α) : records (f ++ g) = records f + records g := by
  simp [records]

theorem counts_le_records (f : CNF α) :
    f.length ≤ records f ∧ (f.map List.length).sum ≤ records f := by
  induction f with
  | nil => simp [records]
  | cons c cs ih =>
    change cs.length + 1 ≤ 1 + c.length + records cs ∧
      c.length + (cs.map List.length).sum ≤ 1 + c.length + records cs
    omega

theorem records_each {n : ℕ} (f : Fin n → CNF α) (b : ℕ)
    (h : ∀ i, records (f i) ≤ b) : records (each f) ≤ n*b := by
  induction n with
  | zero => simp [each, records]
  | succ n ih =>
    simp only [each, List.ofFn_succ, List.flatten_cons, records_append, Nat.succ_mul]
    exact (Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))).trans_eq
      (Nat.add_comm _ _)

@[simp] theorem records_relabel (f : CNF α) (g : α → β) :
    records (f.relabel g) = records f := by
  simp [records, CNF.relabel, CNF.Clause.relabel, List.map_map, Function.comp_def]

abbrev Grid (k d : ℕ) := Fin (d+1) × Fin (2*d+1) × Fin k

def col {d : ℕ} (j : Fin (2*d-1)) (shift : ℕ) (hs : shift ≤ 2) :
    Fin (2*d+1) := ⟨j.val + shift, by have := j.isLt; omega⟩

/-- Columns in each row are indexed from its own left edge. Three successive
entries update the first of their column indices in the next (shifted) row. -/
def transitions {S : Type} {k : ℕ} (e : S ≃ Fin k) (rule : Rule S) (d : ℕ) :
    CNF (Grid k d) :=
  each fun r : Fin d => each fun j : Fin (2*d-1) =>
    each fun a : Fin k => each fun b : Fin k => each fun c : Fin k =>
      [[((r.castSucc, col j 0 (by decide), a), false),
        ((r.castSucc, col j 1 (by decide), b), false),
        ((r.castSucc, col j 2 (by decide), c), false),
        ((r.succ, col j 0 (by decide), e (rule (e.symm a) (e.symm b) (e.symm c))), true)]]

def outputPins {S : Type} {k : ℕ} (e : S ≃ Fin k) (read : S → Bool) (d : ℕ) :
    CNF (Grid k d) := each fun z : Fin k =>
      if read (e.symm z) then [] else [[((Fin.last d, 0, z), false)]]

private theorem gate (a b c out : Bool) :
    (a = false ∨ b = false ∨ c = false ∨ out = true) ↔
      (a = true → b = true → c = true → out = true) := by
  cases a <;> cases b <;> cases c <;> cases out <;> decide

theorem eval_transitions {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S)
    (a : Grid k d → Bool) : (transitions e rule d).eval a = true ↔
    ∀ (r : Fin d) (j : Fin (2*d-1)) (l m h : Fin k),
      a (r.castSucc, col j 0 (by decide), l) = true →
      a (r.castSucc, col j 1 (by decide), m) = true →
      a (r.castSucc, col j 2 (by decide), h) = true →
      a (r.succ, col j 0 (by decide), e (rule (e.symm l) (e.symm m) (e.symm h))) = true := by
  simp [transitions, or_assoc, gate]

theorem eval_outputPins {S : Type} {k d : ℕ} (e : S ≃ Fin k) (read : S → Bool)
    (a : Grid k d → Bool) : (outputPins e read d).eval a = true ↔
      ∀ z : S, a (Fin.last d, 0, e z) = true → read z = true := by
  simp only [outputPins, eval_each]
  constructor
  · intro h z hz
    have check := h (e z)
    cases hr : read z <;> simp_all
  · intro h i
    have check : a (Fin.last d, 0, i) = true → read (e.symm i) = true := by
      simpa using h (e.symm i)
    cases hr : read (e.symm i) <;> cases hm : a (Fin.last d, 0, i) <;> simp_all

/-- Label every state in a genuine run. The column j of row r represents
coordinate j - d + r. The final answer is at column zero. -/
def actual {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S) (start : ℤ → S)
    (v : Grid k d) : Bool :=
  decide (v.2.2 = e (evolve rule start v.1.val ((v.2.1.val : ℤ) - d + v.1.val)))

private theorem evolve_shift {S : Type} (rule : Rule S) (start : ℤ → S) (r d j : ℕ) :
    evolve rule start (r+1) ((j : ℤ) - d + (r+1)) =
      rule (evolve rule start r ((j : ℤ)-d+r))
        (evolve rule start r (((j : ℤ)+1)-d+r))
        (evolve rule start r (((j : ℤ)+2)-d+r)) := by
  simp only [evolve, tickLine]
  congr 2 <;> omega

theorem actual_transitions {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S) (start : ℤ → S) :
    (transitions e rule d).eval (actual e rule start) = true := by
  rw [eval_transitions]
  intro r j a b c ha hb hc
  simp [actual, col] at ha hb hc ⊢
  subst a; subst b; subst c
  simpa using congrArg e (evolve_shift rule start r.val d j.val).symm

theorem actual_output {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S) (start : ℤ → S)
    (read : S → Bool) : (outputPins e read d).eval (actual e rule start) = true ↔
      read (evolve rule start d 0) = true := by
  rw [eval_outputPins]
  simp [actual]

/-- Every satisfying history marks the genuine label at each cell of the backward cone. -/
theorem forces_cell {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S) (start : ℤ → S)
    (a : Grid k d → Bool)
    (initial : ∀ j : Fin (2*d+1), a (0,j,e (start ((j.val : ℤ)-d))) = true)
    (steps : (transitions e rule d).eval a = true)
    (r : ℕ) (hr : r ≤ d) (j : ℕ) (hj : j + 2*r ≤ 2*d) :
    a (⟨r, by omega⟩, ⟨j, by omega⟩, e (evolve rule start r ((j : ℤ)-d+r))) = true := by
  induction r generalizing j with
  | zero => simpa [evolve] using initial ⟨j, by omega⟩
  | succ r ih =>
    let left := evolve rule start r ((j : ℤ)-d+r)
    let middle := evolve rule start r (((j : ℤ)+1)-d+r)
    let right := evolve rule start r (((j : ℤ)+2)-d+r)
    have takeStep := (eval_transitions e rule a).mp steps ⟨r, by omega⟩ ⟨j, by omega⟩
      (e left) (e middle) (e right)
    have h₀ := ih (by omega) j (by omega)
    have h₁ := ih (by omega) (j+1) (by omega)
    have h₂ := ih (by omega) (j+2) (by omega)
    have out := takeStep h₀ (by simpa [middle, col] using h₁) (by simpa [right, col] using h₂)
    simpa [col, left, middle, right, evolve_shift] using out

/-- Every satisfying Boolean assignment marks each genuine state in the cone.
Additional marked states cannot create acceptance, because every rejecting
output state is forbidden by a negative unit clause. -/
theorem forces_output {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S) (start : ℤ → S)
    (read : S → Bool) (a : Grid k d → Bool)
    (initial : ∀ j : Fin (2*d+1), a (0,j,e (start ((j.val : ℤ)-d))) = true)
    (steps : (transitions e rule d).eval a = true) (output : (outputPins e read d).eval a = true) :
    read (evolve rule start d 0) = true := by
  apply (eval_outputPins e read a).mp output
  simpa using forces_cell e rule start a initial steps d (by omega) 0 (by omega)

theorem transition_records {S : Type} {k : ℕ} (e : S ≃ Fin k) (rule : Rule S) (d : ℕ) :
    records (transitions e rule d) ≤ d * ((2*d+1) * (k * (k * (k*5)))) := by
  apply records_each
  intro r
  apply Nat.le_trans (records_each _ _ ?_) (Nat.mul_le_mul_right _ (show 2*d-1 ≤ 2*d+1 by omega))
  intro j
  apply records_each; intro a
  apply records_each; intro b
  apply records_each; intro c
  rfl

theorem output_records {S : Type} {k : ℕ} (e : S ≃ Fin k) (read : S → Bool) (d : ℕ) :
    records (outputPins e read d) ≤ k*2 := by
  apply records_each
  intro i
  cases h : read (e.symm i) <;> simp [h, records]

end PhysicalPnp.LocalCNF
