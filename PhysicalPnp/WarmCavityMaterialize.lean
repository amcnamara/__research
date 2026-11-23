import PhysicalPnp.WarmCavityGraphSize

/-! Materialize finite deletion children on a record list. The graph scan is
shared by the unary and the child builder. Every child receives a copied
core and its own explicit list of absorbed fields. The arithmetic interface
also allows a fixed-width bit implementation. -/

namespace PhysicalPnp.WarmCavityMaterialize

open WarmCavityGraph (Term Graph Node Port Role classify freeze)
open WarmCavityMessages (Weights)

structure ALU (R : Type*) where
  load : ℕ → R
  add : R → R → R
  mul : R → R → R

def native : ALU ℕ := ⟨id,(·+·),(·*·)⟩

def one (a : ALU R) := (a.load 1,a.load 1)
def times (a : ALU R) (w v : R × R) := (a.mul w.1 v.1,a.mul w.2 v.2)

def send (a : ALU R) (s : Bool) (w : R × R) :=
  let three := a.load 3
  let four := a.load 4
  let same := a.add (a.mul four w.1) (a.mul three w.2)
  let diff := a.add (a.mul three w.1) (a.mul four w.2)
  if s then (diff,same) else (same,diff)

structure Work (A : Type*) where
  value : A
  ticks : ℕ

structure Frame (V R : Type*) where
  field : R × R
  core : Graph V
  ports : List (Port V)

def scan [DecidableEq V] (a : ALU R) (v : V) : Graph V → Work (Frame V R)
  | [] => ⟨⟨one a,[],[]⟩,4⟩
  | t::ts =>
    let tail := scan a v ts
    let f := tail.value
    let next := match classify v t with
      | .keep e => {f with core:=e::f.core}
      | .port p => {f with ports:=p::f.ports}
      | .localField h => {f with field:=times a (a.load h.off,a.load h.on) f.field}
    ⟨next,tail.ticks+16⟩

/-- Copy the core spine, charging a read, a record copy and the list control.
All input records and generated fields have bounded-size data. -/
def copy (G : Graph V) : Work (Graph V) :=
  match G with
  | [] => ⟨[],1⟩
  | h::t => let rest := copy t; ⟨h::rest.value,rest.ticks+4⟩

def attached (G : Graph V) : List (Port V) → Work (Graph V)
  | [] => copy G
  | p::ps => let rest := attached G ps; ⟨freeze p false::rest.value,rest.ticks+8⟩

def makeChildren (G : Graph V) : List (Port V) → Work (List (Bool × Node V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let child := attached G ps
    let tail := makeChildren (freeze p true::G) ps
    ⟨(p.1,child.value,p.2)::tail.value,child.ticks+tail.ticks+12⟩

def collect (a : ALU R) (child : Node V → Work (R × R)) : List (Bool × Node V) → Work (R × R)
  | [] => ⟨one a,4⟩
  | p::ps =>
    let h := child p.2
    let tail := collect a child ps
    ⟨times a (send a p.1 h.value) tail.value,h.ticks+tail.ticks+20⟩

/-- The measurement run produces both unnormalized root weights. Cost counters
meter list operations, record operations, and scalar arithmetic primitives. -/
def run [DecidableEq V] (a : ALU R) : ℕ → Node V → Work (R × R)
  | 0,_ => ⟨one a,4⟩
  | d+1,u =>
    let split := scan a u.2 u.1
    let kids := makeChildren split.value.core split.value.ports
    let responses := collect a (run a d) kids.value
    ⟨times a split.value.field responses.value,split.ticks+kids.ticks+responses.ticks+8⟩

private def original (f : WarmCavityGraph.Frame V) : Frame V ℕ := ⟨(f.field.off,f.field.on),f.core,f.ports⟩

private theorem scan_value [DecidableEq V] (v : V) (G : Graph V) :
    (scan native v G).value = original (WarmCavityGraph.remove v G) := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
    cases z : classify v t <;> simp only [scan,WarmCavityGraph.remove,z,ih] <;> rfl

@[simp] theorem copy_value (G : Graph V) : (copy G).value = G := by
  induction G with | nil => rfl | cons t ts ih => simp [copy,ih]

@[simp] theorem attached_value (G : Graph V) (ps : List (Port V)) :
    (attached G ps).value = WarmCavityGraph.absorb ps false G := by
  induction ps with | nil => simp [attached,WarmCavityGraph.absorb] | cons p ps ih => simp [attached,ih,WarmCavityGraph.absorb]

@[simp] theorem children_value (G : Graph V) (ps : List (Port V)) :
    (makeChildren G ps).value = WarmCavityGraph.branches G ps := by
  induction ps generalizing G with
  | nil => rfl
  | cons p ps ih => simp [makeChildren,WarmCavityGraph.branches,ih]

theorem native_collect (f : Node V → Work Weights) (ps : List (Bool × Node V)) :
    (collect native f ps).value = (ps.map (fun p => WarmCavityMessages.send p.1 (f p.2).value)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [collect,List.map_cons,List.prod_cons,ih]; rfl

theorem run_eq [DecidableEq V] (d : ℕ) (u : Node V) :
    (run native d u).value = WarmCavityMessages.eval (WarmCavityGraph.tree V) d u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp only [run,scan_value,original,children_value,native_collect,ih]
    rfl

theorem run_bounded_eq [DecidableEq V] (d : ℕ) (u : WarmCavityGraph.BoundedNode V) :
    (run native d u.val).value = WarmCavityMessages.eval (WarmCavityGraph.boundedTree V) d u := by
  rw [run_eq]
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    change WarmCavityGraph.unary u.val * ((WarmCavityGraph.children u.val).map (fun e =>
      WarmCavityMessages.send e.1 (WarmCavityMessages.eval (WarmCavityGraph.tree V) d e.2))).prod =
      WarmCavityGraph.unary u.val * ((WarmCavityGraph.boundedChildren u).map (fun e =>
      WarmCavityMessages.send e.1 (WarmCavityMessages.eval (WarmCavityGraph.boundedTree V) d e.2))).prod
    have eq := List.attach_map_val (l:=WarmCavityGraph.children u.val)
      (f:=fun e => WarmCavityMessages.send e.1 (WarmCavityMessages.eval (WarmCavityGraph.tree V) d e.2))
    rw [← eq,WarmCavityGraph.boundedChildren,List.map_map]
    congr 2
    apply List.map_congr_left
    intro e _
    exact congrArg (WarmCavityMessages.send e.val.1) (ih ⟨e.val.2,fun w =>
      (WarmCavityGraph.child_degree _ w _ e.property).trans (u.property w)⟩)

end PhysicalPnp.WarmCavityMaterialize
