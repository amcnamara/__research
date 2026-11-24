import PhysicalPnp.ShellCursorNative
import PhysicalPnp.ConeLoader

/-! A native selector may inspect any of the actual public or certificate
bits. Its two-sided work tape lives on private folded tracks. On halt, the
chosen application cursor is physically at the magnitude of the selector's
head; for a measured natural output this is precisely the output. -/
namespace PhysicalPnp.ShellMeasuredInput

open ShellCursor
open ConeLoader (foldedMove nextWest SideOK)

/-- Positive and negative private writable tracks. An unwritten positive
square reads its original raw mark, an unwritten negative square a blank. -/
abbrev Tracks (a : ℕ) := Option (Symbol a) × Option (Symbol a)
def empty (a : ℕ) : Tracks a := (none,none)

def fetch (west : Bool) (original : Mark) (p : Tracks a) : Symbol a :=
  if west then p.2.getD (.inl .blank) else p.1.getD (.inl original)

def write (west : Bool) (value : Symbol a) (p : Tracks a) : Tracks a :=
  if west then (p.1,some value) else (some value,p.2)

private theorem fetched (s t : Bool) (raw : Mark) (v : Symbol a) (p : Tracks a) :
    fetch t raw (write s v p) = if t=s then v else fetch t raw p := by cases t <;> cases s <;> rfl

def virtualTape (x w : Word) (aux : ℕ→Tracks a) (z : ℤ) : Symbol a :=
  fetch (decide (z<0)) (layout x w z.natAbs) (aux z.natAbs)

private theorem raw_tape (C : Machine) (x w : Word) :
    virtualTape x w (fun _=>empty C.workSymbols)=(C.initial x w).tape := by
  funext z
  cases z with
  | ofNat n=>simp [virtualTape,fetch,empty,Machine.initial]
  | negSucc n=>simp [virtualTape,fetch,empty,Machine.initial,layout]

theorem virtual_write (x w : Word) (aux : ℕ→Tracks a) (j : ℤ) (letter : Symbol a) :
    virtualTape x w (Function.update aux j.natAbs (write (decide (j<0)) letter (aux j.natAbs))) =
      Function.update (virtualTape x w aux) j letter := by
  funext z
  by_cases eq:z=j
  · subst z; simp [virtualTape,fetched]
  · by_cases same:z.natAbs=j.natAbs
    · have opp : decide (z<0)≠decide (j<0) := by
        cases z <;> cases j <;> simp_all; omega
      rw [Function.update_of_ne eq]
      unfold virtualTape
      rw [same,Function.update_self,fetched,if_neg opp]
    · simp [virtualTape,Function.update_of_ne eq,Function.update_of_ne same]

private theorem fold_abs (j : ℤ) : ConeLoader.foldPos j=(j.natAbs:ℤ) := by
  cases j <;> simp [ConeLoader.foldPos,Int.natAbs]; omega

private theorem moved (j : ℤ) (west : Bool) (ok : SideOK west j) (dir : Direction) :
    advance (foldedMove west (decide (j.natAbs=0)) dir) j.natAbs=(j+dir.offset).natAbs ∧
      SideOK (nextWest west (decide (j.natAbs=0)) dir) (j+dir.offset) := by
  have z : decide (j.natAbs=0)=decide (j=0) := by simp
  rw [z]
  obtain ⟨eq,side⟩:=ConeLoader.folded_move j west ok dir
  rw [fold_abs,fold_abs] at eq
  refine ⟨?_,side⟩
  have take:=congrArg Int.toNat eq
  have shift (d : Direction) (n : ℕ) : ((n:ℤ)+d.offset).toNat=advance d n := by
    cases d <;> simp [advance,Direction.offset]; omega
  simpa only [shift,Int.toNat_natCast] using take

inductive Mode (q : ℕ) (Q : Type)
  | guest (west : Bool) (s : Fin (q+1))
  | body (key : Q)
  deriving Fintype

private def nextMode (P : Program R A Q) (west : Bool) : Control q→Mode q Q
  | .live s=>.guest west s
  | .halt _=>.body P.start

private def within (q : ℕ) : Q ⊕ Bool → Mode q Q ⊕ Bool
  | .inl s=>.inl (.body s)
  | .inr b=>.inr b

private def project (v : View R (Tracks a × A)) : View R A :=
  ⟨v.raw,v.work.2,v.zero,v.here⟩

def program (C : Machine) (dst : R) (P : Program R A Q) :
    Program R (Tracks C.workSymbols × A) (Mode C.extraStates Q) where
  start:=.guest false 0
  blank:=(empty _,P.blank)
  select | .guest _ _=>dst | .body q=>P.select q
  act
    | .guest west s,v=>
      let side:=west && !v.zero
      let a:=C.transition s (fetch side v.raw v.work.1)
      ⟨(write side a.write v.work.1,v.work.2),foldedMove west v.zero a.move,
        .inl (nextMode P (nextWest west v.zero a.move) a.control)⟩
    | .body q,v=>
      let a:=P.act q (project v)
      ⟨(v.work.1,a.write),a.move,within C.extraStates a.next⟩

def overlay (aux : ℕ→Tracks a) (b : Bank R A) : Bank R (Tracks a × A) :=
  ⟨b.pos,fun j=>(aux j,b.mem j)⟩

def setPosition [DecidableEq R] (b : Bank R A) (dst : R) (n : ℕ) : Bank R A :=
  {b with pos:=Function.update b.pos dst n}

private theorem guest_store [DecidableEq R] (aux : ℕ→Tracks a) (b : Bank R A) (dst : R) (n : ℕ)
    (made : Tracks a) (go : Direction) (k : K⊕Bool) :
    store (overlay aux (setPosition b dst n)) dst ⟨(made,b.mem n),go,k⟩ =
      overlay (Function.update aux n made) (setPosition b dst (advance go n)) := by
  simp only [store,overlay,setPosition,Function.update_self,Function.update_idem]
  congr 1
  funext j
  by_cases e:j=n
  · subst j; simp
  · simp [Function.update_of_ne e]

private theorem body_store [DecidableEq R] (aux : ℕ→Tracks a) (b : Bank R A)
    (r : R) (a : ShellCursor.Action Q A) (k : K⊕Bool) :
    store (overlay aux b) r ⟨(aux (b.pos r),a.write),a.move,k⟩=overlay aux (store b r a) := by
  unfold store overlay
  congr 1
  funext j
  by_cases e:j=b.pos r
  · subst j; simp
  · simp [Function.update_of_ne e]

theorem body_path [DecidableEq R] (C : Machine) (dst : R) (P : Program R A Q) (x w : Word)
    (aux : ℕ→Tracks C.workSymbols) {b c : Bank R A} {k l : Q⊕Bool} {t : ℕ}
    (path : Path P x w k b t l c) :
    Path (program C dst P) x w (within C.extraStates k) (overlay aux b) t
      (within C.extraStates l) (overlay aux c) := by
  induction path with
  | nil=>exact .nil _ _
  | @step q b t k c rest ih=>
    apply Path.step
    let a:=P.act q (view x w b (P.select q))
    change Path _ _ _ (within _ a.next) (store (overlay aux b) (P.select q)
      ⟨(aux (b.pos (P.select q)),a.write),a.move,within _ a.next⟩) _ _ _
    rw [body_store]
    exact ih

private theorem once [DecidableEq R] {P : Program R A Q} {x w : Word} {q : Q} {b c : Bank R A}
    {k : Q⊕Bool} (eq : step P x w q b=(k,c)) : Path P x w (.inl q) b 1 k c := by
  apply Path.step
  rw [eq]
  exact .nil _ _

private theorem live [DecidableEq R] (C : Machine) (dst : R) (P : Program R A Q) (x w : Word)
    (b : Bank R A) (c : C.Config) (aux : ℕ→Tracks C.workSymbols) (west : Bool)
    (virtual : virtualTape x w aux=c.tape) (side : SideOK west c.pos)
    (q : Fin (C.extraStates+1)) (ctrl : c.control=.live q) :
    ∃ aux' west', virtualTape x w aux'=(C.step c).tape ∧ SideOK west' (C.step c).pos ∧
    Path (program C dst P) x w (.inl (.guest west q)) (overlay aux (setPosition b dst c.pos.natAbs)) 1
      (.inl (nextMode P west' (C.step c).control)) (overlay aux' (setPosition b dst (C.step c).pos.natAbs)) := by
  let a:=C.transition q (c.tape c.pos)
  have spec : C.step c=⟨c.pos+a.move.offset,a.control,Function.update c.tape c.pos a.write⟩ := by
    simp [Machine.step,Machine.action,ctrl,a]
  rw [spec]
  let face:=decide (c.pos<0)
  let nxt:=nextWest west (decide (c.pos.natAbs=0)) a.move
  have flag : (west && !decide (c.pos.natAbs=0))=face := by
    simpa [face] using ConeLoader.effective_side c.pos west side
  obtain ⟨shift,ok⟩:=moved c.pos west side a.move
  refine ⟨Function.update aux c.pos.natAbs (write face a.write (aux c.pos.natAbs)),nxt,?_,ok,?_⟩
  · rw [virtual_write,virtual]
  · apply once
    have letter : fetch face (layout x w c.pos.natAbs) (aux c.pos.natAbs)=c.tape c.pos :=
      congrFun virtual _
    simp only [step,program,view,overlay,setPosition,Function.update_self,flag,letter]
    change (Sum.inl (β:=Bool) (nextMode P nxt a.control),store (overlay aux (setPosition b dst c.pos.natAbs)) dst
        ⟨(write face a.write (aux c.pos.natAbs),b.mem c.pos.natAbs),
         foldedMove west (decide (c.pos.natAbs=0)) a.move,Sum.inl (β:=Bool) (nextMode P nxt a.control)⟩) = _
    rw [guest_store,shift]
    rfl

private theorem follows_steps [DecidableEq R] (C : Machine) (dst : R) (P : Program R A Q)
    (x w : Word) (b : Bank R A) (u : ℕ)
    (prior : ∀j<u,∃q,(C.run (C.initial x w) j).control=.live q) :
    let c:=C.run (C.initial x w) u
    ∃ aux west, virtualTape x w aux=c.tape ∧ SideOK west c.pos ∧
      Path (program C dst P) x w (.inl (program C dst P).start)
        (overlay (fun _=>empty _) (setPosition b dst 0)) u (.inl (nextMode P west c.control))
        (overlay aux (setPosition b dst c.pos.natAbs)) := by
  induction u with
  | zero=>
    exact ⟨fun _=>empty _,false,raw_tape C x w,by simp [SideOK,Machine.initial,Machine.run],.nil _ _⟩
  | succ u ih=>
    obtain ⟨aux,west,semantic,ok,path⟩:=ih (fun j h=>prior j (by omega))
    obtain ⟨q,ctrl⟩:=prior u (by omega)
    obtain ⟨aux',west',semantic',ok',next⟩:=live C dst P x w b _ aux west semantic ok q ctrl
    rw [ctrl] at path
    exact ⟨aux',west',semantic',ok',path.join next⟩

open private first_halt from PhysicalPnp.ConeLoader

/-- The application receives its original memory unchanged. Its selected
register starts at zero; the native selector uses that register for its head. -/
theorem prefix_path [DecidableEq R] (C : Machine) (dst : R) (P : Program R A Q)
    (x w : Word) (b : Bank R A) (start : b.pos dst=0) (u n : ℕ) (a : Bool)
    (halt : (C.run (C.initial x w) u).control=.halt a) (value : (C.run (C.initial x w) u).pos=(n:ℤ)) :
    ∃ v ≤ u, ∃ aux, Path (program C dst P) x w (.inl (program C dst P).start)
      (overlay (fun _=>empty _) b) v (.inl (.body P.start)) (overlay aux (setPosition b dst n)) := by
  obtain ⟨j,small,same,liveBefore⟩:=first_halt C (C.initial x w) u a halt
  obtain ⟨aux,west,_,_,path⟩:=follows_steps C dst P x w b j liveBefore
  rw [same,halt,value] at path
  have zero : setPosition b dst 0=b := by simp [setPosition,←start,Function.update_eq_self]
  exact ⟨j,small,aux,by simpa only [zero,nextMode,Int.natAbs_natCast] using path⟩

end PhysicalPnp.ShellMeasuredInput
