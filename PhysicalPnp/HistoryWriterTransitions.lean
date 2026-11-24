import PhysicalPnp.HistoryWriterRecordProgram

/-! A single native tape program emits every four-literal transition clause
across a growing tableau, with adjacent cells sharing their numerical SAT
names. The three state values and their local update are finite tables of
the verifier. Row and column counters are reused across all lengths. -/
namespace PhysicalPnp.HistoryWriter.Transitions

open Std.Sat RecordProgram RecordCode LocalCNF Stream

inductive Reg | row | col | depth | interior | input | witness | blanks | origin
  deriving DecidableEq, Fintype

def eachForm (f : Fin m→Form Reg) := many (List.ofFn f)

@[simp] theorem each_raw (f : Fin m→Form Reg) (x : Word) (a : Reg→ℕ) :
    (eachForm f).raw x a=(List.ofFn (fun i=>(f i).raw x a)).flatten := by
  simp only [eachForm,raw_many,List.flatMap_def,List.map_ofFn,Function.comp_def]

@[simp] theorem each_safe (f : Fin m→Form Reg) : (eachForm f).Safe ↔ ∀i,(f i).Safe := by
  simp [eachForm,List.forall_mem_ofFn_iff]

theorem each_quiet (f : Fin m→Form Reg) (r : Reg) (h : ∀i,¬(f i).changes r) : ¬(eachForm f).changes r := by
  simp [eachForm,List.mem_ofFn, h]

def cell (rows : List Reg) (dr : ℕ) (cols : List Reg) (dc q : ℕ) (sign : Bool) : RecordCode.Literal Reg :=
  ⟨[⟨rows,dr⟩,⟨cols,dc⟩,⟨[],q⟩],sign⟩

@[simp] theorem raw_cell (rs cs : List Reg) (dr dc q : ℕ) (s : Bool) (a : Reg→ℕ) :
    (cell rs dr cs dc q s).raw a=(Tuple.name ((rs.map a).sum+dr) ((cs.map a).sum+dc) q,s) := by
  simp [cell,RecordCode.Literal.raw,spelling,Tuple.name,Field.total]

def gate (l m h v : Fin k) : Form Reg := .clause [
  cell [.row] 0 [.col] 0 l false,cell [.row] 0 [.col] 1 m false,
  cell [.row] 0 [.col] 2 h false,cell [.row] 1 [.col] 0 v true]

def program (e : S≃Fin k) (rule : Rule S) : Form Reg :=
  .loop .row .depth (.loop .col .interior (eachForm fun l=>eachForm fun m=>eachForm fun h=>
    gate l m h (e (rule (e.symm l) (e.symm m) (e.symm h)))))

theorem quiet {e : S≃Fin k} {rule : Rule S} (r : Reg) (hr : r≠.row) (hc : r≠.col) :
    ¬(program e rule).changes r := by
  simp only [program,Form.changes,hr,hc,false_or]
  iterate 3 (apply each_quiet; intro)
  exact id

theorem safe (e : S≃Fin k) (rule : Rule S) : (program e rule).Safe := by
  simp only [program,Form.Safe,Form.changes,each_safe]
  refine ⟨by decide,?_,by decide,?_,fun _ _ _=>True.intro⟩
  · simp only [ne_eq,reduceCtorEq,false_or]
    iterate 3 (apply each_quiet; intro)
    exact id
  · iterate 3 (apply each_quiet; intro)
    exact id

theorem relabel_each {A B : Type} (f : Fin n→CNF A) (g : A→B) :
    (each f).relabel g=each (fun i=>(f i).relabel g) := by
  simp [each,CNF.relabel,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem raw_eq (e : S≃Fin k) (rule : Rule S) (x : Word) (a : Reg→ℕ) (d : ℕ)
    (depth : a .depth=d) (cols : a .interior=2*d-1) :
    (program e rule).raw x a=Tuple.formula e rule d := by
  simp only [Tuple.formula,transitions,relabel_each]
  simp [program,Form.raw,gate,each_raw,each,
    Tuple.spell,col,CNF.relabel,CNF.Clause.relabel,Function.update_apply,depth,cols]

def initial (n d c w z : ℕ) : Reg→ℕ
  | .row | .col | .origin =>0
  | .depth=>d | .interior=>c | .input=>n | .witness=>w | .blanks=>z

noncomputable def settings (d c w z : Polynomial ℕ) : Bounds.Settings (Option Reg) :=
  [(some .depth,d),(some .interior,c),(some .input,Polynomial.X),(some .witness,w),(some .blanks,z)]

theorem setup (d c w z : Polynomial ℕ) (n : ℕ) :
    Bounds.install (settings d c w z) n (zero (Option Reg))=
      ⟨Option.elim' 0 (initial n (d.eval n) (c.eval n) (w.eval n) (z.eval n)),[]⟩ := by
  have eq (u v : Bank (Option Reg)) (hr : u.reg=v.reg) (ho : u.out=v.out) : u=v := by cases u; cases v; congr
  apply eq
  · funext p
    cases p with
    | none=>rfl
    | some r=>cases r <;> simp [Bounds.install,settings,initial,Stream.set,zero,Function.update_apply]
  · rfl

/-- Use the two changing registers as indices and keep five named input
parameters available to every clause program on this finite alphabet. -/
theorem writer (f : Form Reg) (hs : f.Safe) (changed : ∀ r, f.changes r → r = Reg.row ∨ r = Reg.col)
    (d c w z : Polynomial ℕ) : MachineReduction.Writes (fun x=>BinarySATRaw.code
      (f.raw x (initial x.length (d.eval x.length) (c.eval x.length) (w.eval x.length) (z.eval x.length)))) := by
  apply RecordProgram.writes f hs (settings d c w z) (Polynomial.X+d+c+w+z)
  · intro x; exact setup ..
  · intro x r; cases r <;> simp [initial] <;> omega
  · intro x r h; rcases changed r h with h|h <;> cases h <;> rfl

/-- All transition records, all native output marks, one finite control for
every raw input length. One extra row permits a polynomial interior width
even when the polynomial vanishes at small input lengths. -/
theorem writes (e : S≃Fin k) (rule : Rule S) (t : Polynomial ℕ) :
    MachineReduction.Writes (fun x=>Tuple.file e rule (t.eval x.length+1)) := by
  have run:=writer (program e rule) (safe e rule) (by
    intro r h; by_contra! no; exact quiet r no.1 no.2 h) (t+1) (2*t+1) 0 0
  convert run using 1
  funext x
  unfold Tuple.file
  congr 1
  symm
  apply raw_eq
  · simp [initial]
  · simp [initial]; omega

end PhysicalPnp.HistoryWriter.Transitions
