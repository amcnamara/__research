import PhysicalPnp.OraclePhysical
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

/-! A uniform finite-table query machine with a two-sided work tape,
two one-way input and certificate cursors, and an address buffer.
One push writes one address bit. An ask costs a transition and returns
the cell at the complete address. The initial work tape has the ordinary
input-delimiter-certificate layout used by PhysicalPnp.Machine. -/
namespace PhysicalPnp.OraclePhysical.Native

inductive Buffer where
  | keep | clear | push (bit : Bool)
  deriving DecidableEq,Fintype

private instance : Fintype Direction :=
  Fintype.ofList [.left,.stay,.right] (fun d=>by cases d <;> decide)

inductive Op (q a : ℕ) where
  | step (popX popW : Bool) (move : Direction) (write : Symbol a) (buffer : Buffer) (next : Control q)
  | ask (no yes : Control q)
  | done (b : Bool)
  deriving DecidableEq,Fintype

structure Code where
  extraStates : ℕ
  workSymbols : ℕ
  transition : Fin (extraStates+1) → Option Bool → Option Bool → Symbol workSymbols → Op extraStates workSymbols

abbrev Machine := Code

structure Config (M : Code) where
  pos : ℤ
  control : Control M.extraStates
  tape : ℤ→Symbol M.workSymbols
  input : Word
  certificate : Word
  rev : Word

def initial (M : Code) (x w : Word) : Config M :=
  ⟨0,.live 0,fun i=>.inl (layout x w i),x,w,[]⟩

def edit (op : Buffer) (rev : Word) :=
  match op with
  | .keep=>rev
  | .clear=>[]
  | .push b=>b::rev

def advance (s : Config M) (popX popW : Bool) (d : Direction) (write : Symbol M.workSymbols)
    (op : Buffer) (next : Control M.extraStates) : Config M :=
  ⟨s.pos+d.offset,next,Function.update s.tape s.pos write,
    if popX then s.input.tail else s.input,if popW then s.certificate.tail else s.certificate,edit op s.rev⟩

def current (M : Code) (s : Config M) (i : Fin (M.extraStates+1)) :=
  M.transition i s.input.head? s.certificate.head? (s.tape s.pos)

def outcome : Control q→Bool
  | .halt b=>b
  | .live _=>false

def unroll (M : Code) : ℕ → Config M → Reader
  | 0,s=>.leaf (outcome s.control)
  | t+1,s=>match s.control with
    | .halt b=>.leaf b
    | .live i=>match current M s i with
      | .done b=>.leaf b
      | .step px pw d write op next=>unroll M t (advance s px pw d write op next)
      | .ask no yes=>.ask s.rev.reverse (fun b=>unroll M t {s with control:=if b then yes else no})

def tree (M : Code) (t : ℕ) (x w : Word) := unroll M t (initial M x w)

@[simp] theorem halted (M : Code) (t : ℕ) (s : Config M) (b : Bool) :
    unroll M t {s with control:=.halt b} = .leaf b := by cases t <;> rfl

def tick (M : Code) (a : Oracle) (s : Config M) : Config M :=
  match s.control with
  | .halt _=>s
  | .live i=>match current M s i with
    | .done b=>{s with control:=.halt b}
    | .step px pw d write op next=>advance s px pw d write op next
    | .ask no yes=>{s with control:=if a s.rev.reverse then yes else no}

def run (M : Code) (a : Oracle) : ℕ→Config M→Config M
  | 0,s=>s
  | t+1,s=>run M a t (tick M a s)

private theorem run_halted (M : Code) (a : Oracle) (t : ℕ) (s : Config M) (h : s.control=.halt b) :
    run M a t s=s := by
  induction t with
  | zero=>rfl
  | succ t ih=>simpa only [run,tick,h] using ih

/-- Tree semantics exactly matches the physical register and tape transitions. -/
theorem unroll_run (M : Code) (a : Oracle) (t : ℕ) (s : Config M) :
    (unroll M t s).run a=outcome (run M a t s).control := by
  induction t generalizing s with
  | zero=>rfl
  | succ t ih=>
    cases h : s.control with
    | halt b=>
      simp only [unroll,h,UniqueProbeTranscript.Tree.run,run,tick,run_halted M a t s h,outcome]
    | live i=>
      cases inst : current M s i with
      | done b=>
        simp only [unroll,h,inst,UniqueProbeTranscript.Tree.run,run,tick]
        rw [run_halted M a t _ (b:=b) rfl]
        rfl
      | step px pw d write op next=>simpa only [unroll,h,inst,run,tick] using ih (advance s px pw d write op next)
      | ask no yes=>
        simpa only [unroll,h,inst,run,tick,UniqueProbeTranscript.Tree.run] using
          (ih {s with control:=if a s.rev.reverse then yes else no})

private theorem edit_length (op : Buffer) (s : Word) : (edit op s).length≤s.length+1 := by
  cases op <;> simp [edit]

private theorem bounds (M : Code) (t : ℕ) (s : Config M) (a : Oracle) :
    (unroll M t s).cost a≤t ∧ ∀q b,(q,b)∈(unroll M t s).trace a → q.length≤s.rev.length+t := by
  induction t generalizing s with
  | zero=>simp [unroll,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace]
  | succ t ih=>
    cases h : s.control with
    | halt b=>simp [unroll,h,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace]
    | live i=>
      cases inst : current M s i with
      | done b=>simp [unroll,h,inst,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace]
      | step px pw d write op next=>
        let c:=advance s px pw d write op next
        have hb:=ih c
        simp only [unroll,h,inst]
        refine ⟨hb.1.trans (Nat.le_succ _),fun q b mem=>(hb.2 q b mem).trans ?_⟩
        change (edit op s.rev).length+t≤s.rev.length+(t+1)
        have cut:=edit_length op s.rev
        omega
      | ask no yes=>
        let c : Config M:={s with control:=if a s.rev.reverse then yes else no}
        have hb:=ih c
        simp only [unroll,h,inst,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace,List.length_cons]
        refine ⟨Nat.succ_le_succ hb.1,?_⟩
        intro q b mem
        rcases List.mem_cons.mp mem with eq|rest
        · obtain rfl:=congrArg Prod.fst eq
          simp
        · exact (hb.2 q b rest).trans (Nat.le_succ _)

theorem tree_cost (M : Code) (t : ℕ) (x w : Word) (a : Oracle) : (tree M t x w).cost a≤t :=
  (bounds M t (initial M x w) a).1

theorem tree_within (M : Code) (t : ℕ) (x w : Word) (a : Oracle) (q : Word) (b : Bool)
    (h : (q,b)∈(tree M t x w).trace a) : q.length≤t := by
  simpa only [initial,List.length_nil,zero_add] using (bounds M t (initial M x w) a).2 q b h

instance : Countable Code := by
  let pack : (Σq : ℕ,Σa : ℕ,Fin (q+1)→Option Bool→Option Bool→Symbol a→Op q a)→Code :=
    fun ⟨q,a,table⟩=>⟨q,a,table⟩
  apply Function.Surjective.countable (f:=pack)
  rintro ⟨q,a,table⟩
  exact ⟨⟨q,a,table⟩,rfl⟩

instance : Nonempty Code := ⟨⟨0,0,fun _ _ _ _=>.done false⟩⟩

theorem enumerate : ∃e : ℕ→Code,Function.Surjective e := exists_surjective_nat Code

def InP (a : Oracle) (L : Language) :=
  ∃(M : Code) (p : Polynomial ℕ),∀x,(tree M (p.eval x.length) x []).run a=L x

def InNP (a : Oracle) (L : Language) :=
  ∃(M : Code) (size time : Polynomial ℕ),∀x,L x=true ↔
    ∃w : Word,w.length≤size.eval x.length ∧ (tree M (time.eval x.length) x w).run a=true

theorem p_subset_np (a : Oracle) (L : Language) (h : InP a L) : InNP a L := by
  obtain ⟨M,p,good⟩:=h
  refine ⟨M,0,p,fun x=>?_⟩
  constructor
  · intro hx; exact ⟨[],by simp,(good x).trans hx⟩
  · rintro ⟨w,hw,hit⟩
    have eq : w=[] := by simpa using hw
    simpa only [eq,good] using hit

end PhysicalPnp.OraclePhysical.Native
