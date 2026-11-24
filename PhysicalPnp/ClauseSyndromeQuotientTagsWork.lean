import PhysicalPnp.ClauseSyndromeQuotientTagsRaw

/-! Count the two-coordinate padding operations in the executable tagged board
writer. Each padding operation makes two index shifts and at most two insertions
on sets of size at most the final register width. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Tags

def signalWriter : (n : ℕ)→Signal r→Counted (Signal (width r n))
  | 0,s=>⟨s,0⟩
  | n+1,s=>
    let prior:=signalWriter n s
    ⟨extendBits prior.value,prior.calls+1⟩

theorem signal_writer (n : ℕ) (s : Signal r) :
    (signalWriter n s).value=encode n s ∧ (signalWriter n s).calls=n := by
  induction n with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>simp [signalWriter,encode,ih]

def boardWriter : (cs : List (Cell r))→Counted (List (Cell (width r cs.length)))
  | []=>⟨[],0⟩
  | c::cs=>
    let prior:=boardWriter cs
    let l:=signalWriter cs.length c.left
    let h:=signalWriter cs.length c.right
    ⟨headCell ⟨l.value,h.value⟩::repeatCell _::prior.value.map (Tile.liftCell extendBits),
     prior.calls+l.calls+h.calls+2*prior.value.length+4⟩

theorem board_writer (cs : List (Cell r)) :
    (boardWriter cs).value=board cs ∧ (boardWriter cs).calls=3*cs.length^2+cs.length := by
  induction cs with
  | nil=>exact ⟨rfl,rfl⟩
  | cons c cs ih=>
    simp only [boardWriter,board,ih.1,ih.2,(signal_writer ..).1,(signal_writer ..).2,
      count,List.length_cons,Tile.liftCell,true_and]
    ring

def write (cs : List (Cell r)) (t : Signal r) :=
  let b:=boardWriter cs
  let s:=signalWriter cs.length t
  Counted.mk (b.value,s.value) (b.calls+s.calls)

theorem writing (cs : List (Cell r)) (t : Signal r) :
    (write cs t).value=(board cs,encode cs.length t) ∧ (write cs t).calls=3*cs.length^2+2*cs.length := by
  simp [write,board_writer,signal_writer]; omega

end PhysicalPnp.ClauseSyndrome.Quotient.Tags
