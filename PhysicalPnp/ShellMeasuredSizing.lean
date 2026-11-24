import PhysicalPnp.ShellMeasuredSizingCode
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! A finite list of fixed polynomials in a measured position compiles to one
cursor program. A coefficient list is compiled by Horner's rule to nested
unit-increment loops. Numeric certificates and public words can vary freely
once the finite program has been compiled. -/
namespace PhysicalPnp.ShellCursor.Measured
open ClockProgram (Script)

private def increments (a : ℕ) : Script R :=
  match a with
  | 0=>.skip
  | k+1=>.seq .emit (increments k)

private theorem increments_safe (a : ℕ) : (increments a : Script R).Safe := by
  induction a with
  | zero=>trivial
  | succ k ih=>exact ⟨trivial,ih⟩

private theorem increments_value (a : ℕ) : (increments a : Script R).output=Polynomial.C a := by
  induction a with
  | zero=>simp [increments,Script.output]
  | succ k ih=>simp [increments,Script.output,ih,add_comm]

/-- Emit the polynomial with coefficients f(0),...,f(k-1), beginning with k
clear counters. The script is constructed from the coefficients and depth. -/
def horner : (k : ℕ) → (ℕ→ℕ) → Script (Fin k)
  | 0,_=>.skip
  | k+1,f=>.seq (increments (f 0)) (.loop 0 ((horner k (fun j=>f (j+1))).map Fin.succ))

theorem horner_safe (k : ℕ) (f : ℕ→ℕ) : (horner k f).Safe := by
  induction k generalizing f with
  | zero=>trivial
  | succ k ih=>
    refine ⟨increments_safe _,Script.safe_map (Fin.succ_injective k) (horner k (fun j=>f (j+1))) (ih _),?_⟩
    intro used
    obtain ⟨i,_,hit⟩:=(Script.uses_map ..).mp used
    exact Fin.succ_ne_zero i hit

theorem horner_coeff (k : ℕ) (f : ℕ→ℕ) (j : ℕ) :
    (horner k f).output.coeff j=if j < k then f j else 0 := by
  induction k generalizing f j with
  | zero=>simp [horner,Script.output]
  | succ k ih=>
    cases j with
    | zero=>simp [horner,Script.output,increments_value,Polynomial.coeff_X_mul_zero]
    | succ j=>
      simp only [horner,Script.output,increments_value,Script.output_map,Polynomial.coeff_add,
        Polynomial.coeff_C_succ,Polynomial.coeff_X_mul,zero_add,Nat.succ_lt_succ_iff]
      exact ih (fun j=>f (j+1)) j

theorem horner_eq (p : Polynomial ℕ) : (horner (p.natDegree+1) p.coeff).output=p := by
  ext j
  rw [horner_coeff]
  split
  · rfl
  · rename_i out; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

def item (u : R × Polynomial ℕ) : Code.Item R :=
  ⟨u.1,u.2.natDegree+1,horner (u.2.natDegree+1) u.2.coeff⟩

def code (req : List (R × Polynomial ℕ)) := (req.map item).reverse

private theorem safe_code (req : List (R × Polynomial ℕ)) : ∀i∈code req,i.script.Safe := by
  intro i hi
  obtain ⟨u,_,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp hi)
  exact horner_safe _ _

theorem requests_code (req : List (R × Polynomial ℕ)) : Code.requests (code req)=req := by
  simp [Code.requests,code,List.map_reverse,List.map_map,item,horner_eq,Function.comp_def]

abbrev Cursor (req : List (R × Polynomial ℕ)) := Code.Cursor (code req)
abbrev State (req : List (R × Polynomial ℕ)) (Q : Type) := Code.State Q (code req)

def source (req : List (R × Polynomial ℕ)) : Cursor req := Code.source (code req)
def app (req : List (R × Polynomial ℕ)) (r : R) : Cursor req := Code.app (code req) r
def body (req : List (R × Polynomial ℕ)) (q : Q) : State req Q := Code.body (code req) q
def resume (req : List (R × Polynomial ℕ)) (q : Q⊕Bool) : State req Q ⊕ Bool := Code.resume (code req) q

def bank (req : List (R × Polynomial ℕ)) (m : ℕ) (b : Bank R A) : Bank (Cursor req) A :=
  Code.bank (code req) m b

/-- Only static coefficients and the finite continuation determine the control
and register types. The measured value is read from one external cursor. -/
def wrapper (req : List (R × Polynomial ℕ)) (P : Program R A Q) : Program (Cursor req) A (State req Q) :=
  Code.program (code req) P

noncomputable def cost (req : List (R × Polynomial ℕ)) : Polynomial ℕ := Code.cost (code req)

theorem separate (req : List (R × Polynomial ℕ)) (r : R) : source req≠app req r :=
  Code.separate (code req) r

@[simp] theorem source_pos (req : List (R × Polynomial ℕ)) (m : ℕ) (b : Bank R A) :
    (bank req m b).pos (source req)=m := Code.source_pos .. 

@[simp] theorem app_pos (req : List (R × Polynomial ℕ)) (m : ℕ) (b : Bank R A) (r : R) :
    (bank req m b).pos (app req r)=b.pos r := Code.app_pos ..

@[simp] theorem bank_mem (req : List (R × Polynomial ℕ)) (m : ℕ) (b : Bank R A) :
    (bank req m b).mem=b.mem := Code.bank_mem ..

theorem prepare [DecidableEq R] (req : List (R × Polynomial ℕ)) (P : Program R A Q)
    (x w : Word) (m : ℕ) (b : Bank R A) :
    ∃u ≤ (cost req).eval m, Path (wrapper req P) x w (.inl (wrapper req P).start) (bank req m b)
      u (.inl (body req P.start)) (bank req m (Sizing.withSizes id m b req)) := by
  have h:=Code.prepare (code req) (safe_code req) P x w m b
  rw [requests_code] at h
  exact h

theorem body_path [DecidableEq R] (req : List (R × Polynomial ℕ)) (P : Program R A Q)
    (x w : Word) (m : ℕ) {q z : Q⊕Bool} {t : ℕ} {a b : Bank R A} (p : Path P x w q a t z b) :
    Path (wrapper req P) x w (resume req q) (bank req m a) t (resume req z) (bank req m b) :=
  Code.body_path (code req) P x w m p

end PhysicalPnp.ShellCursor.Measured
