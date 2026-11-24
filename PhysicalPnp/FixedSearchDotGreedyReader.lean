import PhysicalPnp.FixedSearchDotGreedyReaderLoop
import PhysicalPnp.FixedSearchDotGreedyReaderRaw
import PhysicalPnp.FixedSearchDotGreedyReaderPins

/-! The executable predictor stores the four current file tails in
four concrete fields. Advancing a cursor takes one list tail and keeps
the other three positions. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

private structure Tails where
  left : List Mark
  right : List Mark
  count : List Mark
  backup : List Mark

private def Tails.get (s : Tails) : Reg→List Mark
  | .left => s.left | .right => s.right | .count => s.count | .backup => s.backup

private def Tails.pop (s : Tails) : Reg→Tails
  | .left => {s with left:=s.left.tail}
  | .right => {s with right:=s.right.tail}
  | .count => {s with count:=s.count.tail}
  | .backup => {s with backup:=s.backup.tail}

private theorem Tails.view_pop (s : Tails) (r : Reg) :
    (s.pop r).get=BinarySATCursors.update (advance r) s.get := by
  funext i
  cases r <;> cases i <;> rfl

private def walk : ℕ→Mode Phase→Tails→Bool
  | 0,_,_ => false
  | t+1,q,s =>
    let r:=cursor q.1
    match (s.get r).headD .blank with
    | .bit b => match onBit driver q b with
      | .inl out => out
      | .inr q' => walk t q' (s.pop r)
    | _ => false

private theorem walk_eq (t : ℕ) (q : Mode Phase) (s : Tails) :
    walk t q s=execute driver .boot t q s.get := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    cases head : (s.get (cursor q.1)).headD .blank with
    | blank => simp only [walk,execute,program,BinarySATCursors.read,show driver.side=cursor from rfl,head]
    | delimiter => simp only [walk,execute,program,BinarySATCursors.read,show driver.side=cursor from rfl,head]
    | bit b =>
      cases which : onBit driver q b with
      | inl v => simp only [walk,head,which,execute,program,BinarySATCursors.read,show driver.side=cursor from rfl]
      | inr r =>
        simp only [walk,head,which,execute,program,BinarySATCursors.read,show driver.side=cursor from rfl]
        rw [ih,Tails.view_pop]

/-- A total Boolean operation on raw bits. All four cursors share the
original input and independently retain their positions. -/
def answer (w : Word) : Bool :=
  let s:=BinarySATCursors.raw w []
  walk (4*w.length+5) (start .boot) ⟨s,s,s,s⟩

theorem answer_eq (w : Word) : answer w=ordinary driver .boot w := by
  unfold answer ordinary
  rw [walk_eq]
  have same : (Tails.mk (BinarySATCursors.raw w []) (BinarySATCursors.raw w [])
      (BinarySATCursors.raw w []) (BinarySATCursors.raw w [])).get=initial w := by
    funext i; cases i <;> rfl
  rw [same]

noncomputable abbrev predictor := machine driver Phase.boot

theorem native_answer (w : Word) :
    (predictor.run (predictor.initial w []) (8*(w.length+2)^2)).control=.halt (answer w) := by
  rw [answer_eq]
  exact native driver .boot w

theorem answer_inP : InP answer := by
  refine ⟨predictor,8*(Polynomial.X+2)^2,fun w=>?_⟩
  simpa using native_answer w

end PhysicalPnp.FixedSearch.DotGreedyReader
