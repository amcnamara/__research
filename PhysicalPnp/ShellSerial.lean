import PhysicalPnp.ShellSerialGeometry
import Mathlib.Data.Fintype.Pi

/-! Uniform serial evaluation of the entire box surface. The scratch row
includes an empty slot for each interior coordinate. All geometry is derived
from d and m. Row updates read only the previous materialized list. -/
namespace PhysicalPnp.ShellSerial

abbrev Tags (d : ℕ) := Port d → Bool

def walls (p : Coord d m) (z : Port d) : Bool :=
  if z.2 then p z.1==Fin.last (m+1) else p z.1==0

structure Device (d : ℕ) (A : Type) where
  load : Tags d → Mark → A
  tick : Tags d → A → (Port d → Option A) → A
  read : A → Bool

def marks (x w : Word) := x.map Mark.bit ++ [.delimiter] ++ w.map Mark.bit

def onInput (p : Coord (d+1) m) := (List.finRange d).all fun j=>p j.succ==0

def load (D : Device (d+1) A) (x w : Word) (p : Site (d+1) m) :=
  D.load (walls p.val) (if onInput p.val then layout x w (p.val 0).val else .blank)

def next (D : Device d A) (row : Site d m→A) (p : Site d m) :=
  D.tick (walls p.val) (row p) (fun z=>(neighbor p z).map row)

def timeline (D : Device d A) (row : Site d m→A) : ℕ→Site d m→A
  | 0=>row
  | j+1=>next D (timeline D row j)

def answer (D : Device (d+1) A) (m t : ℕ) (x w : Word) :=
  D.read (timeline D (load D x w) t (origin d m))

abbrev Buffer (A : Type) := List (Option A)

def render (row : Site d m→A) : Buffer A :=
  List.ofFn fun j : Fin (volume d m)=>(site? ((number m d).symm j)).map row

@[simp] theorem render_length (row : Site d m→A) : (render row).length=volume d m := by simp [render]

def portIndex (d : ℕ) : Fin (d*2) ≃ Port d :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)

structure Plan (d m : ℕ) where
  tag : Vector Bool (d*2)
  neighbor : Vector (Option (Fin (volume d m))) (d*2)

def plan (p : Site d m) : Plan d m :=
  ⟨Vector.ofFn fun j=>walls p.val (portIndex d j),
    Vector.ofFn fun j=>(neighbor p (portIndex d j)).map (fun v=>number m d v.val)⟩

/-- A fixed-order list, generated once. Each row stores at most 2d links. -/
def directory (d m : ℕ) : List (Option (Plan d m)) :=
  List.ofFn fun i : Fin (volume d m)=>(site? ((number m d).symm i)).map plan

structure Job (A : Type) where
  value : A
  work : ℕ

/-- Scan from the start of the old row, charging every inspected list cell. -/
def lookup : List A → ℕ → Job (Option A)
  | [],_=>⟨none,1⟩
  | v::_,0=>⟨some v,1⟩
  | _::vs,i+1=>let h:=lookup vs i; ⟨h.value,h.work+1⟩

theorem lookup_value (xs : List A) (i : ℕ) : (lookup xs i).value=xs[i]? := by
  induction xs generalizing i with
  | nil=>simp [lookup]
  | cons a xs ih=>cases i <;> simp [lookup,ih]

theorem lookup_cost (xs : List A) (i : ℕ) : (lookup xs i).work≤xs.length+1 := by
  induction xs generalizing i with
  | nil=>simp [lookup]
  | cons a xs ih=>cases i <;> simp [lookup]; exact ih _

def gather (xs : Buffer A) (j : Option (Fin N)) : Job (Option A) := match j with
  | none=>⟨none,1⟩
  | some i=>let g:=lookup xs i.val; ⟨g.value.join,g.work+1⟩

theorem gather_cost (xs : Buffer A) (j : Option (Fin N)) : (gather xs j).work≤xs.length+2 := by
  cases j with
  | none=>simp [gather]
  | some i=>exact Nat.succ_le_succ (lookup_cost xs i.val)

theorem gather_value (row : Site d m→A) (p : Site d m) (z : Port d) :
    (gather (render row) ((neighbor p z).map fun v=>number m d v.val)).value=(neighbor p z).map row := by
  cases neighbor p z with
  | none=>rfl
  | some v=>simp [gather,lookup_value,render,List.getElem?_ofFn,address,site_on]

/-- Evaluate every port once into a finite array before the rule table is read. -/
def update (D : Device d A) (old : Buffer A) (site : Fin (volume d m)) (q : Option (Plan d m)) : Job (Option A) :=
  match q with
  | none=>⟨none,1⟩
  | some s=>
    let center:=gather old (some site)
    let ns:=Vector.ofFn fun j=>gather old (s.neighbor.get j)
    let val:=center.value.map fun a=>D.tick (fun z=>s.tag.get ((portIndex d).symm z)) a
      (fun z=>(ns.get ((portIndex d).symm z)).value)
    ⟨val,center.work+((List.ofFn fun j=>(ns.get j).work).sum)+8*(d+1)⟩

private theorem vector_lookup (f : Fin n→A) (j : Fin n) : (Vector.ofFn f).get j=f j := by simp [Vector.get]

private theorem sum_cap (f : Fin n→ℕ) (h : ∀i,f i≤a) : (List.ofFn f).sum≤n*a := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul]
    exact Nat.add_le_add (h 0) (ih (Fin.tail f) (fun i=>h i.succ)) |>.trans_eq (Nat.add_comm ..)

theorem update_work (D : Device d A) (old : Buffer A) (site : Fin (volume d m)) (q : Option (Plan d m)) :
    (update D old site q).work≤(2*d+1)*(old.length+2)+8*(d+1) := by
  cases q with
  | none=>simp [update]; omega
  | some s=>
    simp only [update,vector_lookup]
    have a:=gather_cost old (some site)
    have b:=sum_cap (fun j=>(gather old (s.neighbor.get j)).work) (fun j=>gather_cost old (s.neighbor.get j))

    rw [Nat.add_mul,one_mul,Nat.mul_comm 2 d]
    omega

def applyPlan (D : Device d A) (old : Buffer A) (ps : List (Option (Plan d m))) : Job (Buffer A) :=
  let jobs:=ps.zipWith (fun s j=>update D old j s) (List.finRange (volume d m))
  ⟨jobs.map Job.value,(jobs.map Job.work).sum+4*(ps.length+1)⟩

private theorem wiredJobs (D : Device d A) (old : Buffer A) :
    (directory d m).zipWith (fun s j=>update D old j s) (List.finRange (volume d m)) =
      List.ofFn (fun j=>update D old j ((site? ((number m d).symm j)).map plan)) := by
  apply List.ext_getElem
  · simp [directory]
  · intro i ha hb; simp [directory]

theorem one_step (D : Device d A) (row : Site d m→A) :
    (applyPlan D (render row) (directory d m)).value=render (next D row) := by
  simp only [applyPlan,wiredJobs,List.map_ofFn,render]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  cases edge:site? ((number m d).symm i) with
  | none=>rfl
  | some p=>
    have loc : p.val=(number m d).symm i := by
      unfold site? at edge
      split at edge
      · exact (congrArg Subtype.val (Option.some.inj edge)).symm
      · contradiction
    have mid : (gather (render row) (some i)).value=some (row p) := by
      simp [gather,lookup_value,render,List.getElem?_ofFn,←loc,site_on]
    change (update D (render row) i (some (plan p))).value=some (next D row p)
    have tagEq : (fun z=>(plan p).tag.get ((portIndex d).symm z))=walls p.val := by
      funext z; simp [plan,vector_lookup]
    simp only [update,mid,Option.map,tagEq,next,vector_lookup]
    congr 2
    funext z
    simpa only [plan,vector_lookup,Equiv.apply_symm_apply] using gather_value row p z

theorem step_work (D : Device d A) (old : Buffer A) :
    (applyPlan D old (directory d m)).work≤volume d m*((2*d+1)*(old.length+2)+8*(d+1))+4*(volume d m+1) := by
  change ((directory d m).zipWith (fun s j=>update D old j s) (List.finRange (volume d m)) |>.map Job.work).sum+4*((directory d m).length+1)≤_
  rw [wiredJobs D old]
  simp only [List.map_ofFn,Function.comp_def,show (directory d m).length=volume d m by simp [directory]]
  exact Nat.add_le_add_right (sum_cap _ (fun j=>update_work D old j _)) _

def run (D : Device d A) (ps : List (Option (Plan d m))) : ℕ→Buffer A→Job (Buffer A)
  | 0,old=>⟨old,1⟩
  | t+1,old=>let one:=applyPlan D old ps; let rest:=run D ps t one.value; ⟨rest.value,one.work+rest.work+1⟩

private theorem timeline_commute (D : Device d A) (row : Site d m→A) (k : ℕ) :
    timeline D (next D row) k=next D (timeline D row k) := by
  induction k <;> simp_all [timeline]

theorem run_value (D : Device d A) (row : Site d m→A) (t : ℕ) :
    (run D (directory d m) t (render row)).value=render (timeline D row t) := by
  induction t generalizing row with
  | zero=>rfl
  | succ t ih=>simp only [run,one_step,ih,timeline_commute,timeline]

def sweepAllowance (d m : ℕ) :=
  let N:=volume d m
  N*((2*d+1)*(N+2)+8*(d+1))+4*(N+1)+1

theorem run_work (D : Device d A) (row : Site d m→A) (t : ℕ) :
    (run D (directory d m) t (render row)).work≤1+t*sweepAllowance d m := by
  induction t generalizing row with
  | zero=>simp [run]
  | succ t ih=>
    have charge:=step_work (m:=m) D (render row)
    rw [render_length] at charge
    simp only [run,one_step]
    have rest:=ih (next D row)
    dsimp only [sweepAllowance] at *
    rw [Nat.succ_mul]
    omega

end PhysicalPnp.ShellSerial
