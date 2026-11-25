import PhysicalPnp.RingTapePacketsScan

/-! A complete station begins with four coincident field cursors. It discovers
three boundaries, emits all twelve clauses, and parks the cursors at the next
station. The branch count and table are independent of the itinerary. -/
namespace PhysicalPnp.RingTapePackets.Native
open HistoryWriter HistoryWriter.Stream HistoryWriter.Nested
open Cursor

abbrev Procedure := Spans.Chain Cursor

def seqProc (p q : Procedure) : Procedure :=
  letI:=p.finiteQ
  letI:=q.finiteQ
  { Q:=p.Q⊕q.Q, code:=Compose.seq p.code q.code q.start, start:=Compose.toSecond q.start p.start }

def scanning : Procedure := ⟨Scan,scan,some .tag⟩
def aligning (r : Cursor) : Procedure := ⟨Unit,align r,some ()⟩
def printing : Procedure := ⟨(table template).PC,(table template).code,(table template).start⟩

def Run (p : Procedure) (x : Word) (a b : Bank Cursor) (T : ℕ) : Prop :=
  ∃ t ≤ T, Path p.code x p.start a t none b

theorem Run.join {p q : Procedure} {x : Word} {a b c : Bank Cursor} {s t : ℕ}
    (hp : Run p x a b s) (hq : Run q x b c t) : Run (seqProc p q) x a c (s+t) := by
  obtain ⟨u,hu,ru⟩:=hp
  obtain ⟨v,hv,rv⟩:=hq
  exact ⟨u+v,Nat.add_le_add hu hv,Compose.seq_paths ru rv⟩

def round : Procedure := seqProc scanning <| seqProc (aligning .second) <|
  seqProc scanning <| seqProc (aligning .third) <| seqProc scanning <| seqProc printing <|
    seqProc (aligning .first) <| seqProc (aligning .second) (aligning .third)

noncomputable def roundClock : Polynomial ℕ := 8*(Polynomial.X+1)+(table template).cost

def finishPos (pre s : Word) : ℕ := pre.length+(parts s).first.length+(parts s).second.length+(parts s).third.length

theorem round_run (pre s o : Word) :
    let d:=pre.length
    let z:=finishPos pre s
    let f:=parts s
    Run round (pre++s) (bank d d d d o) (bank z z z z (o++body f.first f.second f.third))
      (roundClock.eval (pre++s).length) := by
  let a:=(cut s).1
  let b:=(cut (cut s).2).1
  let c:=(cut (cut (cut s).2).2).1
  let tail:=(parts s).rest
  let x:=pre++s
  let d:=pre.length
  let A:=d+a.length
  let B:=A+b.length
  let C:=B+c.length
  let w:=o++body a b c
  let L:=x.length
  have split : a++b++c++tail=s:=parts_split s
  have all : C≤L := by
    have h:=congrArg List.length split
    simp only [List.length_append] at h
    dsimp only [C,B,A,d,L,x]
    rw [List.length_append]
    omega
  have scan1 : Run scanning x (bank d d d d o) (bank d d d A o) (L+1) := by
    obtain ⟨u,hu,run⟩:=scan_path d d d pre s o
    exact ⟨u,by change u≤a.length+1 at hu;dsimp only [C,B,A] at all;omega,run⟩
  have align2 : Run (aligning second) x (bank d d d A o) (bank d A d A o) (L+1) := by
    have run:=align_path second (by decide) x (bank d d d A o) a.length rfl
    exact ⟨a.length+1,by dsimp only [A,B,C] at all;omega,by simpa only [last_loc,set_second] using run⟩
  have scan2 : Run scanning x (bank d A d A o) (bank d A d B o) (L+1) := by
    obtain ⟨u,hu,run⟩:=scan_path d A d (pre++a) (cut s).2 o
    have eq : (pre++a)++(cut s).2=x := by rw [List.append_assoc];exact congrArg (pre++·) (cut_split s)
    rw [eq,List.length_append] at run
    exact ⟨u,by change u≤b.length+1 at hu;dsimp only [B,C] at all;omega,run⟩
  have align3 : Run (aligning third) x (bank d A d B o) (bank d A B B o) (L+1) := by
    have run:=align_path third (by decide) x (bank d A d B o) (a.length+b.length) (by
      change d+(_+_)=(_+_)+_;omega)
    exact ⟨a.length+b.length+1,by dsimp only [A,B,C] at all;omega,by simpa only [last_loc,set_third] using run⟩
  have scan3 : Run scanning x (bank d A B B o) (bank d A B C o) (L+1) := by
    obtain ⟨u,hu,run⟩:=scan_path d A B (pre++a++b) (cut (cut s).2).2 o
    have eq : (pre++a++b)++(cut (cut s).2).2=x := by
      simp only [a,b,List.append_assoc,cut_split,x]
    rw [eq,List.length_append,List.length_append] at run
    exact ⟨u,by change u≤c.length+1 at hu;dsimp only [C] at all;omega,run⟩
  have write : Run printing x (bank d A B C o) (bank d A B C w) ((table template).cost.eval L) := by
    obtain ⟨u,hu,run⟩:=Nested.executes (table template) (table_safe _) x (delimit pre s) L
      (by intro r;cases r
          all_goals first | exact all | exact Nat.zero_le _ |
              (change d≤L;dsimp only [A,B,C] at all;omega) |
              (change A≤L;dsimp only [B,C] at all;omega) | (change B≤L;dsimp only [C] at all;omega))
      (by intro r hr; by_cases h:r=.scratch
          · subst r;rfl
          · exact (table_quiet _ _ h hr).elim) o
    change _ ≤ (table template).cost.eval L at hu
    dsimp only [x] at run
    rw [station_value] at run
    exact ⟨u,hu,run⟩
  have al1 : Run (aligning first) x (bank d A B C w) (bank C A B C w) (L+1) := by
    have run:=align_path first (by decide) x (bank d A B C w) (a.length+b.length+c.length) (by
      change d+((_+_)+_)=((_+_)+_)+_;omega)
    exact ⟨a.length+b.length+c.length+1,by dsimp only [A,B,C] at all;omega,by simpa only [last_loc,set_first] using run⟩
  have al2 : Run (aligning second) x (bank C A B C w) (bank C C B C w) (L+1) := by
    have run:=align_path second (by decide) x (bank C A B C w) (b.length+c.length) (by
      change A+(_+_)=(_+_)+_;omega)
    exact ⟨b.length+c.length+1,by dsimp only [B,C] at all;omega,by simpa only [last_loc,set_second] using run⟩
  have al3 : Run (aligning third) x (bank C C B C w) (bank C C C C w) (L+1) := by
    have run:=align_path third (by decide) x (bank C C B C w) c.length rfl
    exact ⟨c.length+1,by dsimp only [C] at all;omega,by simpa only [last_loc,set_third] using run⟩
  have h:= scan1.join (align2.join (scan2.join (align3.join (scan3.join (write.join (al1.join (al2.join al3)))))))
  change Run round x _ _ (roundClock.eval L)
  have ticks : roundClock.eval L= L+1+(L+1+(L+1+(L+1+(L+1+((table template).cost.eval L+
      (L+1+(L+1+(L+1)))))))) := by
    simp only [roundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  rw [ticks]
  exact h

end PhysicalPnp.RingTapePackets.Native
