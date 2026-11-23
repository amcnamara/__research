import PhysicalPnp.GroundReadoutGateSoundLowerCore
import PhysicalPnp.LastSymbolMachine

/-! Read the public polarity, incoming accumulator, literal bit and outgoing
accumulator of each occurrence directly from a binary tape. The uniform finite
control has ten states, and uses no work symbols. The input to this decision
problem consists of exposed gate records. -/

namespace PhysicalPnp.GroundReadoutGateNative

open GroundReadoutGateSoundLower (Row Valid)
open GroundReadoutGate (Triple gate)
open private scanMachine scan_result scan_prefix from PhysicalPnp.FiniteObservation

inductive Phase where
  | ready
  | incoming (sign : Bool)
  | literal (sign acc : Bool)
  | outgoing (expected : Bool)
  | failed
  deriving DecidableEq, Fintype

def advance : Phase → Bool → Phase
  | .ready,s => .incoming s
  | .incoming s,a => .literal s a
  | .literal s a,v => .outgoing (a || (v==s))
  | .outgoing expected,out => if out==expected then .ready else .failed
  | .failed,_ => .failed

def complete : Phase → Bool
  | .ready => true
  | _ => false

/-- The delimiter accepts only at a record boundary after a valid prefix. -/
def language (x : Word) : Bool := complete (x.foldl advance .ready)

def record (sign : Bool) (u : Triple) : Word := [sign,u 0,u 1,u 2]

def serialize (sign : Fin b → Bool) (x : Row b) : Word :=
  (List.finRange b).flatMap (fun i => record (sign i) (fun j => x (i,j)))

private theorem bits_length (sign : Fin b → Bool) (x : Row b) (sites : List (Fin b)) :
    (sites.flatMap (fun i => record (sign i) (fun j => x (i,j)))).length = 4*sites.length := by
  induction sites with
  | nil => rfl
  | cons i sites ih => simp [record,List.flatMap_cons,Nat.mul_add] at ih ⊢; omega

theorem length (sign : Fin b → Bool) (x : Row b) : (serialize sign x).length=4*b := by
  simpa [serialize] using bits_length sign x (List.finRange b)

private theorem failed (x : Word) : x.foldl advance .failed=.failed := by
  induction x with
  | nil => rfl
  | cons a x ih => exact ih

private theorem one_record (s : Bool) (u : Triple) :
    (record s u).foldl advance .ready = if gate s u then .ready else .failed := rfl

private theorem fold_records (sign : Fin b → Bool) (x : Row b) (sites : List (Fin b)) :
    (sites.flatMap (fun i => record (sign i) (fun j => x (i,j)))).foldl advance .ready =
      if sites.all (fun i => gate (sign i) (fun j => x (i,j))) then .ready else .failed := by
  induction sites with
  | nil => rfl
  | cons i sites ih =>
    simp only [List.flatMap_cons,List.foldl_append,one_record,List.all_cons]
    by_cases h : gate (sign i) (fun j => x (i,j))=true
    · simpa only [h,ite_true,Bool.true_and] using ih
    · simp only [Bool.eq_false_iff.mpr h,Bool.false_and,Bool.false_eq_true,ite_false,failed]

theorem serialized_iff (sign : Fin b → Bool) (x : Row b) : language (serialize sign x)=true ↔ Valid sign x := by
  unfold language serialize
  rw [fold_records]
  split
  next h => simpa [Valid,complete] using h
  next h => simpa [Valid,complete] using h

/-- Executable bijection with ten native live states; the start state has
number zero. -/
def number : Phase → Fin 10
  | .ready => 0
  | .incoming false => 1
  | .incoming true => 2
  | .literal false false => 3
  | .literal false true => 4
  | .literal true false => 5
  | .literal true true => 6
  | .outgoing false => 7
  | .outgoing true => 8
  | .failed => 9

def phase : Fin 10 → Phase :=
  ![.ready,.incoming false,.incoming true,.literal false false,.literal false true,
    .literal true false,.literal true true,.outgoing false,.outgoing true,.failed]

@[simp] theorem phase_number : ∀ p, phase (number p)=p := by decide
@[simp] theorem number_phase : ∀ i, number (phase i)=i := by decide

private def next (i : Fin 10) (v : Bool) := number (advance (phase i) v)
private def out (i : Fin 10) := complete (phase i)

private theorem numbered (p : Phase) (x : Word) : x.foldl next (number p)=number (x.foldl advance p) := by
  induction x generalizing p with
  | nil => rfl
  | cons v x ih => simpa only [List.foldl_cons,next,phase_number] using ih (advance p v)

def machine : Machine := scanMachine (q:=9) next out

theorem native (x : Word) : (machine.run (machine.initial x []) (x.length+1)).control=.halt (language x) := by
  have h := scan_result (q:=9) next out x
  change (machine.run (machine.initial x []) (x.length+1)).control=Control.halt (out (x.foldl next (number .ready))) at h
  simpa only [numbered,out,phase_number,language] using h

theorem inP : InP language := ⟨machine,Polynomial.X+1,fun x => by simpa using native x⟩

theorem serialized_native (sign : Fin b → Bool) (x : Row b) :
    (machine.run (machine.initial (serialize sign x) []) (4*b+1)).control=.halt true ↔ Valid sign x := by
  rw [←length sign x,native,Control.halt.injEq,serialized_iff]

theorem before_delimiter (x : Word) (t : ℕ) (before : t≤x.length) :
    ∃ q,(machine.run (machine.initial x []) t).control=.live q ∧ (machine.run (machine.initial x []) t).pos=(t:ℤ) := by
  have trace := scan_prefix (q:=9) next out x t before
  change machine.run (machine.initial x []) t=_ at trace
  rw [trace]
  exact ⟨_,rfl,rfl⟩

theorem incomplete (x : Word) (valid : language x=true) (s a v : Bool) :
    language (x++[s])=false ∧ language (x++[s,a])=false ∧ language (x++[s,a,v])=false := by
  have ready : x.foldl advance .ready=.ready := by
    cases h : x.foldl advance .ready <;> simp [language,h,complete] at valid ⊢
  simp [language,List.foldl_append,ready,advance,complete]

/-- Any correct native decider must read through the delimiter on an accepted
word. Appending a single extra polarity bit gives a malformed record with
the identical tape prefix. -/
theorem accepted_latency (M : Machine) (correct : ∀ x : Word,∃ t,
    (M.run (M.initial x []) t).control=.halt (language x)) (x : Word) (accepted : language x=true)
    (t : ℕ) (hit : (M.run (M.initial x []) t).control=.halt true) : x.length+1≤t := by
  by_contra! early
  obtain ⟨u,other⟩ := correct (x++[false])
  have equal := LastSymbolControl.prefix_control M x [] [false] t (by omega)
  simp only [List.append_nil] at equal
  have bad := M.halt_unique _ (equal.symm.trans hit) other
  rw [(incomplete x accepted false false false).1] at bad
  contradiction

theorem empty (sign : Fin 0 → Bool) (x : Row 0) : serialize sign x=[] ∧ language (serialize sign x)=true := by
  exact ⟨rfl,rfl⟩

def exampleSign : Fin 2 → Bool := ![false,true]
def exampleRow (last : Bool) (p : Fin 2 × Fin 3) : Bool :=
  if p.1=0 then ![false,false,true] p.2 else ![false,false,last] p.2

theorem mixed (last : Bool) :
    serialize exampleSign (exampleRow last)=[false,false,false,true,true,false,false,last] ∧
    language (serialize exampleSign (exampleRow last))=(!last) := by cases last <;> decide +kernel

end PhysicalPnp.GroundReadoutGateNative
