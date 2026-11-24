import PhysicalPnp.Locality
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! A single radius-one processor for finite Boolean tape programs.
The work tape stays in place. A second tape of commands travels left at one
site per tick. The head issues a command every two ticks. Its path depends
only on the public command sequence, so every instruction has a distinct
address on the incoming tape. -/
namespace PhysicalPnp.FixedProgram

inductive Move | left | stay | right deriving Fintype, DecidableEq, Repr
inductive Op | keep | load | store | band | bor | neg | setTo (b : Bool)
  deriving Fintype, DecidableEq, Repr

structure Cmd where
  move : Move
  op : Op
  deriving Fintype, DecidableEq, Repr

def idle : Cmd := ⟨.stay,.keep⟩

def offset : Move → ℤ | .left => -1 | .stay => 0 | .right => 1

def Op.result : Op → Bool → Bool → Bool
  | .keep,a,_ | .store,a,_ => a
  | .load,_,b => b
  | .band,a,b => a && b
  | .bor,a,b => a || b
  | .neg,a,_ => !a
  | .setTo b,_,_ => b

def Op.writes : Op → Bool → Bool → Bool
  | .store,a,_ => a
  | _,_,b => b

/-- A finite, public alphabet. The head stores its issue phase and one Boolean register. -/
abbrev Cell := Cmd × Bool × Option (Bool × Bool)

theorem cell_count : Fintype.card Cell=240 := by
  have commands : Fintype.card Cmd=24 := by decide
  simp [Cell,commands]

structure Config where
  pos : ℤ
  acc : Bool
  tape : ℤ → Bool

def issue (ready : Bool) (c : Cmd) := if ready then c else idle

def perform (x : Config) (c : Cmd) : Config :=
  ⟨x.pos+offset c.move,c.op.result x.acc (x.tape x.pos),
    Function.update x.tape x.pos (c.op.writes x.acc (x.tape x.pos))⟩

@[simp] theorem perform_idle (x : Config) : perform x idle=x := by
  cases x; simp [perform,idle,offset,Op.result,Op.writes,Function.update_eq_self]

def run (cs : List Cmd) (x : Config) := cs.foldl perform x

@[simp] theorem run_append (cs ds : List Cmd) (x : Config) :
    run (cs++ds) x=run ds (run cs x) := List.foldl_append

private def write (cell : Cell) : Bool :=
  match cell.2.2 with
  | none => cell.2.1
  | some (ready,a) => (issue ready cell.1).op.writes a cell.2.1

private def send (cell : Cell) (d : Move) : Option (Bool × Bool) :=
  match cell.2.2 with
  | none => none
  | some (ready,a) =>
    let c := issue ready cell.1
    if c.move=d then some (!ready,c.op.result a cell.2.1) else none

def rule (l m r : Cell) : Cell :=
  (r.1, write m,(send l .right).or ((send m .stay).or (send r .left)))

/-- The ordinary loader starts with an idle instruction rail. Running a
program requires preparing the finite instruction image as well. -/
def hardware : LocalDevice where
  State := Cell
  load origin mark := (idle, decide (mark = .bit true), if origin then some (true,false) else none)
  tick := rule
  read := fun cell => cell.2.1
  quiescent := rfl

def line (ready : Bool) (rom : ℤ → Cmd) (x : Config) (i : ℤ) : Cell :=
  (rom i,x.tape i,if x.pos=i then some (ready,x.acc) else none)

private theorem sent (ready : Bool) (rom : ℤ → Cmd) (x : Config) (i : ℤ) (d : Move) :
    send (line ready rom x i) d =
      if x.pos=i ∧ (issue ready (rom x.pos)).move=d
      then some (!ready,(issue ready (rom x.pos)).op.result x.acc (x.tape x.pos)) else none := by
  by_cases same : x.pos=i
  · subst i; simp [send,line]
  · simp [send,line,same]

private theorem written (ready : Bool) (rom : ℤ → Cmd) (x : Config) (i : ℤ) :
    write (line ready rom x i) = (perform x (issue ready (rom x.pos))).tape i := by
  by_cases same : x.pos=i
  · subst i; simp [write,line,perform]
  · simp [write,line,perform,same,Ne.symm same]

theorem tick_line (ready : Bool) (rom : ℤ → Cmd) (x : Config) :
    tickLine rule (line ready rom x) =
      line (!ready) (fun i => rom (i+1)) (perform x (issue ready (rom x.pos))) := by
  funext i
  refine Prod.ext rfl (Prod.ext (written ready rom x i) ?_)
  change (send _ .right).or ((send _ .stay).or (send _ .left)) = _
  simp only [sent]
  simp only [line,perform]
  generalize issue ready (rom x.pos) = c
  cases h : c.move <;> simp [h,offset,show x.pos=i-1 ↔ x.pos+1=i by omega,
    show x.pos=i+1 ↔ x.pos+-1=i by omega]

/-- Across one instruction the incoming tape advances two sites. -/
theorem two_ticks (rom : ℤ → Cmd) (x : Config) :
    tickLine rule (tickLine rule (line true rom x)) =
      line true (fun i => rom (i+2)) (perform x (rom x.pos)) := by
  rw [tick_line,tick_line]
  simp [issue,Int.add_assoc]

def gap : Move → ℕ | .left => 1 | .stay => 2 | .right => 3

theorem gap_pos (d : Move) : 0<gap d := by cases d <;> decide
theorem gap_le (d : Move) : gap d≤3 := by cases d <;> decide
theorem gap_offset (d : Move) : (gap d : ℤ)=offset d+2 := by cases d <;> decide

/-- Public coordinates on the initial instruction tape required by this program. -/
def Feeds (rom : ℤ → Cmd) (at_ : ℤ) : List Cmd → Prop
  | [] => True
  | c::cs => rom at_=c ∧ Feeds rom (at_ + (gap c.move:ℤ)) cs

private theorem feeds_shift (rom : ℤ→Cmd) (d i : ℤ) (cs : List Cmd) :
    Feeds (fun j=>rom (j+d)) i cs ↔ Feeds rom (i+d) cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [Feeds,ih,show i+(gap c.move:ℤ)+d=i+d+gap c.move by omega]

/-- The same physical rule executes every finite straight-line program. -/
theorem executes (cs : List Cmd) (x : Config) (rom : ℤ→Cmd) (h : Feeds rom x.pos cs) :
    evolve rule (line true rom x) (2*cs.length) =
      line true (fun i=>rom (i+(2*cs.length:ℕ))) (run cs x) := by
  induction cs generalizing x rom with
  | nil => simp [evolve,run]
  | cons c cs ih =>
    rcases h with ⟨here,rest⟩
    have next : Feeds (fun j=>rom (j+2)) (perform x c).pos cs := by
      rw [feeds_shift]
      change Feeds rom (x.pos+offset c.move+2) cs
      simpa only [gap_offset,Int.add_assoc] using rest
    have later := ih (perform x c) (fun j=>rom (j+2)) next
    rw [List.length_cons,show 2*(cs.length+1)=2*cs.length+1+1 by omega,
      ← evolve_after_tick, ← evolve_after_tick,two_ticks,here,later]
    apply congrArg (fun r => line true r (run cs (perform x c)))
    funext i
    apply congrArg rom
    omega

/-- The command and its padding occupy precisely the gap to the next fetch. -/
def frame (c : Cmd) : List Cmd := c :: List.replicate (gap c.move-1) idle

def program (cs : List Cmd) : List Cmd := cs.flatMap frame

theorem frame_length (c : Cmd) : (frame c).length=gap c.move := by
  simp only [frame,List.length_cons,List.length_replicate]; have := gap_pos c.move; omega

theorem program_size (cs : List Cmd) : (program cs).length≤3*cs.length := by
  induction cs with
  | nil => simp [program]
  | cons c cs ih =>
    change ((frame c)++program cs).length≤3*(cs.length+1)
    rw [List.length_append,frame_length]
    have := gap_le c.move
    omega

def tapeImage (data : List Cmd) (base i : ℤ) : Cmd :=
  if i<base then idle else (data[(i-base).toNat]?).getD idle

private theorem filled (cs : List Cmd) (base : ℤ) (rom : ℤ→Cmd)
    (loaded : ∀j : Fin (program cs).length, rom (base+j.val)=(program cs)[j.val]) :
    Feeds rom base cs := by
  induction cs generalizing base with
  | nil => trivial
  | cons c cs ih =>
    have valid : 0<(program (c::cs)).length := by
      change 0<((frame c)++program cs).length
      rw [List.length_append,frame_length]
      have := gap_pos c.move; omega
    constructor
    · simpa [program,frame] using loaded ⟨0,valid⟩
    · apply ih
      intro j
      have index : (frame c).length+j.val < (program (c::cs)).length := by
        change _<((frame c)++program cs).length
        rw [List.length_append]; omega
      have fetch := loaded ⟨(frame c).length+j.val,index⟩
      change rom (base+↑((frame c).length+j.val))=((frame c)++program cs)[(frame c).length+j.val] at fetch
      simpa [List.getElem_append_right,frame_length,Int.add_assoc] using fetch

theorem program_feeds (cs : List Cmd) (base : ℤ) :
    Feeds (tapeImage (program cs) base) base cs := by
  apply filled
  intro j
  simp [tapeImage,List.getElem?_eq_getElem,j.isLt]

theorem public_execution (cs : List Cmd) (x : Config) :
    let rom := tapeImage (program cs) x.pos
    evolve rule (line true rom x) (2*cs.length) =
      line true (fun i=>rom (i+(2*cs.length:ℕ))) (run cs x) :=
  executes cs x _ (program_feeds cs x.pos)

end PhysicalPnp.FixedProgram
