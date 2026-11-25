import PhysicalPnp.RingTapePacketsRound

/-! A single native finite tape table expands an entire station itinerary.
It detects the physical delimiter, prints the formula terminator, and
presents the completed output in the machine reduction's fresh-tape layout. -/
namespace PhysicalPnp.RingTapePackets
namespace Native
open HistoryWriter HistoryWriter.Stream

inductive Loop (Q : Type) | test | part (q : Q) | close deriving Fintype

def back : Option Q → Option (Loop Q)
  | none=>some .test | some q=>some (.part q)

def repeatCode (p : Procedure) : Graph Cursor (Loop p.Q)
  | .test=>.point .last (fun v=>match v.raw with
      | .bit _=>.stay (back p.start)
      | _=>.stay (some .close))
  | .part q=>(p.code q).map back
  | .close=>.emit false none

instance : Fintype round.Q := round.finiteQ

noncomputable def streamClock : Polynomial ℕ := (Polynomial.X+1)*(roundClock+2)

private theorem empty_output (k : ℕ) : expandFuel k []=[false] := by cases k <;> rfl

private theorem end_path (pre o : Word) :
    let d:=pre.length
    Path (repeatCode round) pre (some .test) (bank d d d d o) 2 none (bank d d d d (o++[false])) := by
  apply Path.step
  have h : (view pre (bank pre.length pre.length pre.length pre.length o) .last).raw=.delimiter := mark_end pre
  simp only [repeatCode,next,h]
  exact .step (.nil _ _)

theorem loop_path (fuel : ℕ) (pre s o : Word) (enough:s.length≤fuel) :
    let d:=pre.length
    let N:=(pre++s).length
    ∃t≤(fuel+1)*(roundClock.eval N+2),
      Path (repeatCode round) (pre++s) (some .test) (bank d d d d o) t none
        (bank N N N N (o++expandFuel fuel s)) := by
  dsimp only
  induction fuel generalizing pre s o with
  | zero=>
    have nil_ : s=[]:=List.length_eq_zero_iff.mp (by omega)
    subst s
    simp only [List.append_nil,zero_add,one_mul,empty_output]
    exact ⟨2,by omega,end_path pre o⟩
  | succ k ih=>
    cases s with
    | nil=>
      simp only [List.append_nil,empty_output]
      refine ⟨2,?_,end_path pre o⟩
      exact (show 2≤roundClock.eval pre.length+2 by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | cons bit rest=>
      let s:=bit::rest
      let x:=pre++s
      let f:=parts s
      let z:=finishPos pre s
      let w:=o++body f.first f.second f.third
      let nextPre:=pre++f.first++f.second++f.third
      have whole : nextPre++f.rest=x := by
        dsimp only [nextPre,x];simp only [List.append_assoc]
        rw [←List.append_assoc f.first,←List.append_assoc (f.first++f.second),parts_split]
      have bound := parts_short s (by simp [s])
      have small : f.rest.length≤k := by change s.length≤k+1 at enough;change (parts s).rest.length≤k;omega
      obtain ⟨v,hv,rr⟩:=ih nextPre f.rest w small
      rw [whole] at hv rr
      have index : nextPre.length=z := by simp [nextPre,z,finishPos,f,Nat.add_assoc]
      rw [index] at rr
      obtain ⟨u,hu,rs⟩:=round_run pre s o
      have bodyRun:=rs.rename (F:=repeatCode round) Loop.part back (fun _=>rfl) (fun _=>rfl)
      let a:=bank pre.length pre.length pre.length pre.length o
      have begin_ : Path (repeatCode round) x (some .test) a 1 (back round.start) a := by
        apply Path.step
        have h : (view x a .last).raw=.bit bit:=mark_bit pre rest bit
        simp only [repeatCode,next,h]
        exact .nil _ _
      have both:=(begin_.append bodyRun).append rr
      refine ⟨1+u+v,?_,?_⟩
      · change u≤roundClock.eval x.length at hu
        change _≤(k+1+1)*(roundClock.eval x.length+2)
        rw [Nat.add_mul,one_mul]
        omega
      · simpa only [a,back,w,f,s,expandFuel,List.append_assoc] using both

theorem executes (x : Word) :
    ∃t≤streamClock.eval x.length, ∃b, Path (repeatCode round) x (some .test) (zero Cursor) t none b ∧ b.out=expand x := by
  obtain ⟨t,ht,h⟩:=loop_path x.length [] x [] (le_refl _)
  simp only [List.nil_append,List.length_nil] at h ht
  have z : bank 0 0 0 0 []=zero Cursor := by
    unfold bank zero
    congr 1;funext r;cases r <;> rfl
  rw [z] at h
  exact ⟨t,by simpa [streamClock] using ht,_,h,rfl⟩

end Native

/-- One uniform deterministic single-head machine halts and produces the
whole expansion on every input, including empty and partially framed words. -/
theorem writes_expand : MachineReduction.Writes expand :=
  HistoryWriter.Stream.writes (Native.repeatCode Native.round) (some .test) expand Native.streamClock Native.executes

end PhysicalPnp.RingTapePackets
