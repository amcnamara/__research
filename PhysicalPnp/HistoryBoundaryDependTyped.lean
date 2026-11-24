import PhysicalPnp.HistoryBoundaryDependSearch
import PhysicalPnp.ConeLoaderTable

/-! A typed work-symbol and control table has the same light-cone observation
as its numerical machine. The executable entry below accepts the three
operations directly, so computing reachable ranges never enumerates the
device's entire (possibly extremely large) finite alphabet. -/
namespace PhysicalPnp.HistoryBoundaryDepend.Typed

open ConeLoader
open private readState readControl writeControl readSymbol from PhysicalPnp.ConeLoaderTable
open private Source Source.fixed Source.cert source from PhysicalPnp.HistoryCNF
open HistoryBoundaryDegree (result)

abbrev Cell (Q A : Type) := A × Option (Q ⊕ Bool)
abbrev Site (Q A : Type) := Cell Q A × Bool

private def action (P : Table Q A) (q : Q ⊕ Bool) (a : A) : Instr Q A :=
  q.elim (fun s => P.act s a) (fun b => ⟨.stay,.inr b,a⟩)

private def write (P : Table Q A) (c : Cell Q A) := c.2.elim c.1 (fun q => (action P q c.1).write)

private def send (P : Table Q A) (c : Cell Q A) (d : Direction) : Option (Q ⊕ Bool) := do
  let q ← c.2
  let cmd := action P q c.1
  if cmd.move=d then some cmd.next else none

private def lit : Option (Q ⊕ Bool) → Bool
  | some (.inr b) => b
  | _ => false

def load (P : Table Q A) (origin : Bool) (m : Mark) : Site Q A :=
  ((P.input m,if origin then some (.inl P.start) else none),false)

def tick (P : Table Q A) (l c r : Site Q A) : Site Q A :=
  ((write P c.1,(send P l.1 .right).or ((send P c.1 .stay).or (send P r.1 .left))),
    l.2 || c.2 || r.2 || lit c.1.2)

def device [Fintype Q] [Fintype A] (P : Table Q A) : LocalDevice where
  State := Site Q A
  load := load P
  tick := tick P
  read := Prod.snd
  quiescent := rfl

private def decodeCell (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a)
    (c : (P.machine ec ea).Cell) : Cell Q A :=
  (readSymbol P ea c.1,c.2.map (readControl P ec))

private def decode (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a)
    (c : (P.machine ec ea).Site) : Site Q A := (decodeCell P ec ea c.1,c.2)

private theorem action_view (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a)
    (q' : Control q) (a' : Symbol a) :
    let src := (P.machine ec ea).action q' a'
    let dst := action P (readControl P ec q') (readSymbol P ea a')
    (src.move,readControl P ec src.control,readSymbol P ea src.write)=(dst.move,dst.next,dst.write) := by
  cases q' with
  | halt b => rfl
  | live i =>
    dsimp only [Machine.action,Table.machine,action,readControl,Sum.elim_inl]
    generalize P.act (readState P ec i) (readSymbol P ea a')=cmd
    rcases cmd with ⟨m,n,w⟩
    cases n <;> simp [writeControl,readControl,readState,readSymbol]

private theorem write_view (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a) (c : (P.machine ec ea).Cell) :
    readSymbol P ea ((P.machine ec ea).writeSymbol c)=write P (decodeCell P ec ea c) := by
  rcases c with ⟨m,h⟩
  cases h with
  | none => rfl
  | some h => exact congrArg (fun p => p.2.2) (action_view P ec ea h m)

private theorem send_view (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a) (c : (P.machine ec ea).Cell)
    (d : Direction) :
    ((P.machine ec ea).sendHead c d).map (readControl P ec)=send P (decodeCell P ec ea c) d := by
  rcases c with ⟨m,h⟩
  cases h with
  | none => rfl
  | some h =>
    have eq := action_view P ec ea h m
    have move := congrArg Prod.fst eq
    have control := congrArg (fun p => p.2.1) eq
    simp only [Machine.sendHead,send,decodeCell,Option.map_some,Option.bind_some]
    dsimp only at move control
    rw [move]
    split <;> simp_all

private theorem step_view (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a) (l c r : (P.machine ec ea).Site) :
    decode P ec ea ((P.machine ec ea).signalRule l c r)=tick P (decode P ec ea l) (decode P ec ea c) (decode P ec ea r) := by
  have obs : (P.machine ec ea).emits c.1=lit (c.1.2.map (readControl P ec)) := by
    cases h : c.1.2 with
    | none => simp [Machine.emits,h,lit]
    | some u => cases u <;> simp [Machine.emits,h,lit,readControl]
  have distribute (x y : Option (Control q)) :
      (x.or y).map (readControl P ec)=(x.map (readControl P ec)).or (y.map (readControl P ec)) := by
    cases x <;> rfl
  simp only [decode,decodeCell,Machine.signalRule,Machine.tapeRule,tick,write_view,distribute,send_view,obs]

/-- The typed circuit and its numerical encoding agree on every pair of
actual input and certificate words, at every observation time. -/
theorem trajectory_view [Fintype Q] [Fintype A] (P : Table Q A) (ec : Q ≃ Fin q) (ea : A ≃ Fin a)
    (x z : Word) (d : ℕ) : result (device P) x z d = result (P.machine ec ea).device x z d := by
  let actual := (P.machine ec ea).device
  have atTime (t : ℕ) (i : ℤ) :
      decode P ec ea (evolve actual.tick (Verification.loadPair actual x z) t i)=
        evolve (tick P) (Verification.loadPair (device P) x z) t i := by
    induction t generalizing i with
    | zero =>
      by_cases loc : i=0 <;>
        simp [evolve,Verification.loadPair,actual,Machine.device,device,load,decode,decodeCell,
          readControl,readState,readSymbol,loc]
    | succ t ih =>
      change decode P ec ea ((P.machine ec ea).signalRule _ _ _) = tick P _ _ _
      rw [step_view,ih,ih,ih]
  exact (congrArg Prod.snd (atTime d 0)).symm

/-- No global enumeration of typed control values is used in this entry. -/
def execute [DecidableEq S] (loadMark : Bool → Mark → S) (R : Rule S) (read : S → Bool)
    (x : Word) (w d : ℕ) (exactLength : Bool := false) : Report :=
  let first (i : ℤ) : Finset S :=
    let mark := loadMark (decide (i=0))
    match source x w i with
    | .fixed m => {mark m}
    | .cert _ => {mark .blank,mark (.bit false),mark (.bit true)}
  let p := build R read d first
  let keep := slots x w p.needed
  let verdict (v : Word) :=
    let initial (i : ℤ) := loadMark (decide (i=0)) (layout x v i)
    let run := contract R d (segment initial (0-(d:ℤ)) (2*d+1))
    (run.1.head?.map read).getD false
  let found := scan verdict (if exactLength then group keep w else trials keep)
  ⟨found.1,keep.card,p.forward,p.backward,found.2,found.2*d^2⟩

theorem execute_eq (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    execute D.load D.tick D.read x w d=solve D x w d := rfl

theorem fixed_complete (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    (execute D.load D.tick D.read x w d true).witness.isSome=true ↔
      ∃ z : Word, z.length=w ∧ result D x z d=true := by
  let keep := active D x w d
  change (scan (fun v => (HistoryBoundaryDegree.trajectory D x v d).1) (group keep w)).1.isSome=true ↔ _
  rw [scan_find,List.find?_isSome]
  simp only [HistoryBoundaryDegree.trajectory_eq]
  constructor
  · rintro ⟨v,hv,yes⟩
    exact ⟨v,mem_group_length keep w v hv,yes⟩
  · rintro ⟨z,rfl,yes⟩
    obtain ⟨v,mem,eq⟩ := fixed_representative keep z
    have len := mem_group_length keep z.length v mem
    exact ⟨v,mem,(same_on D x v z _ d len.le le_rfl eq).trans yes⟩

theorem fixed_sound (D : LocalDevice) [DecidableEq D.State] (x z : Word) (w d : ℕ)
    (found : (execute D.load D.tick D.read x w d true).witness=some z) :
    z.length=w ∧ result D x z d=true := by
  let keep := active D x w d
  change (scan (fun v => (HistoryBoundaryDegree.trajectory D x v d).1) (group keep w)).1=some z at found
  rw [scan_find] at found
  have yes := List.find?_some (p:=fun v => (HistoryBoundaryDegree.trajectory D x v d).1) found
  exact ⟨mem_group_length _ _ z (List.mem_of_find?_eq_some found),
    by simpa only [HistoryBoundaryDegree.trajectory_eq] using yes⟩

theorem fixed_count (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    (execute D.load D.tick D.read x w d true).trajectories ≤ 2^(active D x w d).card := by
  let keep := active D x w d
  change (scan _ (group keep w)).2≤2^keep.card
  apply (scan_le _ _).trans
  rw [group_count]
  apply Nat.pow_le_pow_right (by decide)
  simpa [bitsAt] using (List.length_filter_le (fun i : ℕ => decide (i<w)) (keep.sort (·≤·)))

theorem fixed_visits (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    (execute D.load D.tick D.read x w d true).trajectories=
    (scan (fun v => (HistoryBoundaryDegree.trajectory D x v d).1) (group (active D x w d) w)).2 := rfl

theorem fixed_relevant (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    (execute D.load D.tick D.read x w d true).relevant=(active D x w d).card := rfl

theorem fixed_work (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    let r := execute D.load D.tick D.read x w d true
    r.rangeCells=d^2 ∧ r.sensitivityCells≤d^2 ∧ r.ruleCalls=r.trajectories*d^2 := by
  have prep := work D.tick D.read d (boundary D x w)
  exact ⟨prep.1,prep.2,rfl⟩

end PhysicalPnp.HistoryBoundaryDepend.Typed
