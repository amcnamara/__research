import PhysicalPnp.ClauseCubeMassBound

/-! Instrument the association-list implementation. One join constructs and
tests one signed union; one probe visits or allocates one accumulator record
during insertion. The counters distinguish these operations from the
internal bit cost of finite-set and integer operations. -/
namespace PhysicalPnp.ClauseCubeMass.Work

open Std.Sat

structure Insert (n : ℕ) where
  value : Table n
  probes : ℕ

def insertReport (s : Key n) (z : ℤ) : Table n→Insert n
  | []=>⟨if z=0 then [] else [(s,z)],1⟩
  | (t,w)::rest=>
    if t=s then ⟨if w+z=0 then rest else (t,w+z)::rest,1⟩ else
      let r:=insertReport s z rest;⟨(t,w)::r.value,r.probes+1⟩

theorem insert_value (s : Key n) (z : ℤ) (T : Table n) : (insertReport s z T).value=put s z T := by
  induction T with
  | nil=>rfl
  | cons p t ih=>obtain ⟨u,w⟩:=p;by_cases same:u=s <;> simp [insertReport,put,same,ih]

private theorem insert_cost (s : Key n) (z : ℤ) (T : Table n) :
    (insertReport s z T).probes≤T.length+1 ∧ (insertReport s z T).value.length≤T.length+1 := by
  induction T with
  | nil=>by_cases zero:z=0 <;> simp [insertReport,zero]
  | cons p t ih=>
    obtain ⟨u,w⟩:=p
    by_cases same:u=s
    · by_cases zero:w+z=0
      · simp [insertReport,same,zero];omega
      · simp [insertReport,same,zero]
    · simp [insertReport,same];omega

structure Report (n : ℕ) where
  value : Table n
  joins : ℕ
  probes : ℕ

def subtractReport (veto : Key n) : Table n→Table n→Report n
  | [],acc=>⟨acc,0,0⟩
  | (s,z)::rest,acc=>
    let u:=s∪veto
    let a:=if Consistent u then insertReport u (-z) acc else ⟨acc,0⟩
    let r:=subtractReport veto rest a.value
    ⟨r.value,r.joins+1,r.probes+a.probes⟩

private theorem sub_value (veto : Key n) (T acc : Table n) :
    (subtractReport veto T acc).value=subtractInto veto T acc ∧ (subtractReport veto T acc).joins=T.length := by
  induction T generalizing acc with
  | nil=>exact ⟨rfl,rfl⟩
  | cons p ts ih=>obtain ⟨s,z⟩:=p;by_cases ok:Consistent (s∪veto) <;> simp [subtractReport,subtractInto,ok,insert_value,ih]

private theorem sub_cost (veto : Key n) (T acc : Table n) :
    (subtractReport veto T acc).probes≤T.length*(acc.length+T.length+1) := by
  induction T generalizing acc with
  | nil=>simp [subtractReport]
  | cons p ts ih=>
    obtain ⟨s,z⟩:=p
    let a:=if Consistent (s∪veto) then insertReport (s∪veto) (-z) acc else (⟨acc,0⟩ : Insert n)
    have sizes : a.probes≤acc.length+1 ∧ a.value.length≤acc.length+1 := by
      dsimp only [a];split
      · exact insert_cost _ _ _
      · simp
    have bound:=ih a.value
    have rem:=Nat.mul_le_mul_left ts.length (show a.value.length+ts.length+1≤acc.length+(ts.length+1)+1 by omega)
    change (subtractReport veto ts a.value).probes+a.probes≤(ts.length+1)*(acc.length+(ts.length+1)+1)
    rw [Nat.succ_mul];omega

def run : Formula n→Table n→Report n
  | [],T=>⟨T,0,0⟩
  | c::cs,T=>
    let a:=subtractReport c.toFinset T T
    let r:=run cs a.value
    ⟨r.value,r.joins+a.joins,r.probes+a.probes⟩

def report (F : Formula n) := run F (initial n)

private theorem run_value (F : Formula n) (T : Table n) : (run F T).value=F.foldl step T := by
  induction F generalizing T with
  | nil=>rfl
  | cons c cs ih=>simp only [run,ih,(sub_value ..).1,List.foldl_cons,step]

theorem value (F : Formula n) : (report F).value=table F := run_value F _

private theorem run_work (U : Finset (Key n)) (F : Formula n) (T : Table n) (good : Good (·∈U) T)
    (closed : ∀c∈F,∀s∈U,Consistent (s∪c.toFinset)→s∪c.toFinset∈U) :
    (run F T).joins≤F.length*U.card ∧ (run F T).probes≤F.length*(U.card*(2*U.card+1)) := by
  induction F generalizing T with
  | nil=>simp [run]
  | cons c cs ih=>
    have data:=(sub_value c.toFinset T T).1
    change (subtractReport c.toFinset T T).value=step T c at data
    have next_:=step_good _ T c good (closed c List.mem_cons_self)
    obtain ⟨steps,cost⟩:=ih (step T c) next_ (fun q h=>closed q (List.mem_cons_of_mem _ h))
    have cells:=good_size U T good
    have scanned:=(sub_value c.toFinset T T).2
    have computed:=sub_cost c.toFinset T T
    have one:=Nat.mul_le_mul cells (show T.length+T.length+1≤2*U.card+1 by omega)
    simp only [run,data,scanned,List.length_cons]
    rw [Nat.succ_mul cs.length U.card,Nat.succ_mul cs.length (U.card*(2*U.card+1))];omega

/-- With h possible union keys and m input clauses this performs at most
m*h consistency-tested unions and m*h*(2h+1) association-list probes. -/
theorem bound (F : Formula n) (U : Finset (Key n)) (closed : Closed F (·∈U)) :
    (report F).joins≤F.length*U.card ∧ (report F).probes≤F.length*(U.card*(2*U.card+1)) := by
  apply run_work U F (initial n) _ closed.2
  simp [Good,initial,keys,closed.1]

end PhysicalPnp.ClauseCubeMass.Work
