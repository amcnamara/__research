import PhysicalPnp.OracleMachineCatalog
import PhysicalPnp.PaddedOracleOrdinary
import PhysicalPnp.ConeLoaderComparison

/-! An executable enumeration of ordinary polynomial-time languages. Each
index fixes a finite transition table and a list of monomials for a local
deadline. Even a nonhalting guest gives a total, polynomial-time observation.
The report evaluates the origin's finite cone by successive shrinking sweeps. -/
namespace PhysicalPnp.ProjectionPaddingReaders

open OraclePhysical

/-- Interpret every catalog entry as an ordinary single-head transition
table. Only the tape instruction is retained; a query instruction rejects. -/
def ordinary (C : Native.Code) : Machine where
  extraStates := C.extraStates
  workSymbols := C.workSymbols
  transition q s := match C.transition q none none s with
    | .step _ _ d w _ next => ⟨d,next,w⟩
    | .ask _ _ => ⟨.stay,.halt false,s⟩
    | .done b => ⟨.stay,.halt b,s⟩

@[simp] theorem ordinary_silent (M : Machine) : ordinary (PaddedOracle.silent M)=M := rfl

def machine (i : ℕ) := ordinary (Catalog.entry i).1
def terms (i : ℕ) := (Catalog.entry i).2.2

/-- The extra local ticks let a halting signal anywhere on the guest tape
reach the origin. -/
def horizon (i n : ℕ) : ℕ :=
  let t := Catalog.ticks (terms i) n
  t+t+1

noncomputable def clock (i : ℕ) : Polynomial ℕ :=
  Catalog.poly (terms i)+Catalog.poly (terms i)+1

@[simp] theorem clock_eval (i n : ℕ) : (clock i).eval n=horizon i n := by
  simp [clock,horizon,Catalog.eval_poly]

private def sample (M : Machine) (x : Word) (t : ℕ) : Bool × ℕ :=
  let D := M.device
  let (row,calls) := contract D.tick t (segment (D.start x) (0-(t:ℤ)) (2*t+1))
  ((row.head?.map D.read).getD false,calls)

private theorem sample_eq (M : Machine) (x : Word) (t : ℕ) :
    sample M x t=(M.device.output x t,t^2) := by
  dsimp only [sample]
  rw [contract_cone M.device.tick (M.device.start x) t 0]
  rfl

/-- Decode the finite table and the supplied polynomial terms once per
call. The second component counts applications of the finite local rule. -/
def report (i : ℕ) (x : Word) : Bool × ℕ :=
  let e := Catalog.entry i
  let t := Catalog.ticks e.2.2 x.length
  sample (ordinary e.1) x (t+t+1)

def reader (i : ℕ) (x : Word) : Bool := (report i x).1

theorem report_eq (i : ℕ) (x : Word) :
    report i x=((machine i).device.output x (horizon i x.length),(horizon i x.length)^2) :=
  sample_eq (machine i) x (horizon i x.length)

theorem read_eq (i : ℕ) (x : Word) :
    reader i x=(machine i).device.output x (horizon i x.length) :=
  congrArg Prod.fst (report_eq i x)

theorem local_work (i : ℕ) (x : Word) : (report i x).2=(horizon i x.length)^2 :=
  congrArg Prod.snd (report_eq i x)

/-- Every index individually has a fixed, polynomial-clocked ordinary
single-head decider, including malformed descriptions and nonhalting guests. -/
theorem reader_inP (i : ℕ) : InP (reader i) := by
  exact inLocalP_iff_inP.mp ⟨(machine i).device,clock i,fun x=>by rw [clock_eval,read_eq]⟩

/-- A guest decision within the recorded clock is transmitted faithfully. -/
theorem read_of_halt (i : ℕ) (x : Word) (b : Bool)
    (halt : ((machine i).run ((machine i).initial x []) (Catalog.ticks (terms i) x.length)).control=.halt b) :
    reader i x=b := by
  rw [read_eq]
  simpa only [horizon,LocalDevice.output,(machine i).device_start] using (machine i).origin_output x [] _ b halt

@[simp] theorem reader_zero (x : Word) : reader 0 x=true := read_of_halt 0 x true rfl
@[simp] theorem reader_one (x : Word) : reader 1 x=false := read_of_halt 1 x false rfl

theorem machine_clock_onto (M : Machine) (p : Polynomial ℕ) :
    ∃i, machine i=M ∧ ∀n,Catalog.ticks (terms i) n=p.eval n := by
  obtain ⟨s,rfl⟩:=Catalog.poly_onto p
  obtain ⟨i,desc⟩:=Catalog.entry_onto (PaddedOracle.silent M,[],s)
  exact ⟨i,by simp [machine,desc],fun n=>by simp [terms,desc,Catalog.eval_poly]⟩

theorem covers (L : Language) (mem : InP L) : ∃i,reader i=L := by
  obtain ⟨M,p,halt⟩:=mem
  obtain ⟨i,tab,ticks⟩:=machine_clock_onto M p
  subst M
  refine ⟨i,funext fun x=>?_⟩
  apply read_of_halt
  rw [ticks]
  exact halt x

theorem range_iff (L : Language) : (∃i,reader i=L) ↔ InP L :=
  ⟨fun ⟨i,eq⟩=>eq ▸ reader_inP i,covers L⟩

end PhysicalPnp.ProjectionPaddingReaders
