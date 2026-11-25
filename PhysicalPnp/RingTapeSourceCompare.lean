import PhysicalPnp.RingTapeSourceRanks
import PhysicalPnp.RingTapeCursors

/-! Native equality of two numerical literal names at public sign positions. Two
independent cursors read the little-endian fields in lockstep. A closed field supplies
zeroes while the other cursor continues through any remaining digits. -/
namespace PhysicalPnp.RingTapeSource.Machine

open HistoryWriter.Stream RingTape

inductive Port | outer | candidate | later deriving Fintype, DecidableEq
inductive Reg | ptr (p : Port) | tick | left | right | lbit | rbit | equal
  | syntax | flag | found | blocked | zero deriving Fintype, DecidableEq

def put (r : Reg) : Bool → Program Reg
  | true => seq (clear r) (inc r)
  | false => clear r

@[simp] theorem updated_reg (b : Bank Reg) (r i : Reg) (v : ℕ) :
    (HistoryWriter.Stream.set b r v).reg i=if i=r then v else b.reg i := by
  simp only [HistoryWriter.Stream.set,Function.update_apply]

@[simp] theorem updated_out (b : Bank Reg) (r : Reg) (v : ℕ) :
    (HistoryWriter.Stream.set b r v).out=b.out := rfl

@[simp] theorem doubled_set (b : Bank Reg) (r : Reg) (a c : ℕ) :
    HistoryWriter.Stream.set (HistoryWriter.Stream.set b r a) r c=HistoryWriter.Stream.set b r c := by
  simp [HistoryWriter.Stream.set,Function.update_idem]

@[simp] theorem put_run (r : Reg) (v : Bool) (x : Word) (b : Bank Reg) :
    (put r v).run x b=HistoryWriter.Stream.set b r v.toNat := by
  cases v <;> simp [put,seq,clear,inc]

def high (x : Word) (i : ℕ) := x[i]?.getD false

def rawHigh (v : View Reg) := decide (v.raw=.bit true)

theorem raw_high (w : Word) (s : Bank Reg) (r : Reg) : rawHigh (view w s r)=high w (s.reg r) := by
  let i:=s.reg r
  change decide (layout w [] i=.bit true)=high w i
  have hn : ¬(i:ℤ)<0 := by omega
  by_cases h:i<w.length
  · have hm : i<(w.map Mark.bit).length := by simpa using h
    simp [layout,hn,List.getElem?_append_left hm,high,List.getElem?_eq_getElem h]
  · have hm : (w.map Mark.bit).length≤ i := by simpa using (Nat.le_of_not_gt h)
    simp only [layout,hn,if_false,Int.toNat_natCast,List.map_nil,List.append_nil,
      List.getElem?_append_right hm,List.length_map,high,List.getElem?_eq_none (by omega : w.length≤ i)]
    cases i-w.length <;> rfl

def jump (x : Word) (i : ℕ) := if high x i then i+2 else i
def digit (x : Word) (i : ℕ) := high x i && high x (i+1)
def remaining (x : Word) (i : ℕ) := BinarySATGrammar.address (x.drop i)

private theorem field_bit (s : Word) :
    BinarySATGrammar.address s =
      Nat.bit (s[0]?.getD false && s[1]?.getD false)
        (BinarySATGrammar.address (if s[0]?.getD false then s.drop 2 else s)) := by
  rcases s with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> rfl

theorem remaining_step (x : Word) (i : ℕ) :
    remaining x i=Nat.bit (digit x i) (remaining x (jump x i)) := by
  have h:=field_bit (x.drop i)
  simp only [List.getElem?_drop,Nat.add_zero] at h
  cases z:x[i]?.getD false <;> simpa [remaining,digit,high,jump,z,List.drop_drop] using h

private theorem part_eq (a b : Bool) (i j : ℕ) : Nat.bit a i=Nat.bit b j ↔ a=b ∧ i=j := by
  cases a <;> cases b <;> simp [Nat.bit] <;> omega

private theorem progressed (x : Word) (i j : ℕ) (h : remaining x i=0 ∨ j≤ i) :
    remaining x (jump x i)=0 ∨ j+1≤jump x i := by
  by_cases on_ : high x i=true
  · rcases h with zero|lt
    · left
      have t:Nat.bit (digit x i) (remaining x (jump x i))=Nat.bit false 0 :=
        (remaining_step x i).symm.trans zero
      exact ((part_eq ..).mp t).2
    · right; simp [jump,on_];omega
  · left
    have value:=remaining_step x i
    simp [jump,digit,on_,Nat.bit] at value ⊢
    omega

def readDigit (r dst : Reg) : Program Reg :=
  branch r rawHigh (seq (inc r) (seq (branch r rawHigh (put dst true) (put dst false)) (inc r)))
    (put dst false)

private theorem read_out (r f : Reg) (w : Word) (s : Bank Reg) : ((readDigit r f).run w s).out=s.out := by
  simp only [readDigit,branch,seq,inc,put_run]
  split <;> (try split) <;> rfl

private theorem read_ptr (r f : Reg) (ne : r≠f) (w : Word) (s : Bank Reg) :
    ((readDigit r f).run w s).reg r=jump w (s.reg r) := by
  simp only [readDigit,branch,seq,inc,put_run,raw_high,updated_reg,↓reduceIte]
  split <;> simp_all [jump]
  split <;> simp [ne]

private theorem read_flag (r f : Reg) (ne : r≠f) (w : Word) (s : Bank Reg) :
    ((readDigit r f).run w s).reg f=(digit w (s.reg r)).toNat := by
  simp only [readDigit,branch,seq,inc,put_run,raw_high,updated_reg,↓reduceIte]
  split <;> simp_all [digit,Ne.symm ne]
  split <;> simp_all

private theorem read_keep (r f i : Reg) (hr : i≠r) (hf : i≠f) (w : Word) (s : Bank Reg) :
    ((readDigit r f).run w s).reg i=s.reg i := by
  apply (readDigit r f).keeps
  simp [readDigit,branch,seq,inc,put,clear,hr,hf]

private def differs : Program Reg :=
  branch .lbit (fun v=>v.right (some .rbit)) (clear .equal)
    (branch .rbit (fun v=>v.right (some .lbit)) (clear .equal) skip)

private theorem differs_run (w : Word) (s : Bank Reg) :
    differs.run w s=if s.reg .lbit=s.reg .rbit then s else HistoryWriter.Stream.set s .equal 0 := by
  simp only [differs,branch,clear,skip,view,at_,decide_eq_true_eq]
  split <;> split <;> (try split) <;> first | rfl | (exfalso;omega)

private def compareTick := seq (readDigit .left .lbit) (seq (readDigit .right .rbit) differs)

private theorem one_tick (w : Word) (s : Bank Reg) :
    let t:=compareTick.run w s
    t.reg .left=jump w (s.reg .left) ∧ t.reg .right=jump w (s.reg .right) ∧
      (0<t.reg .equal ↔ 0<s.reg .equal ∧ digit w (s.reg .left)=digit w (s.reg .right)) ∧
      t.out=s.out := by
  let a:=(readDigit .left .lbit).run w s
  let b:=(readDigit .right .rbit).run w a
  have left0 : a.reg .left=jump w (s.reg .left) := read_ptr _ _ (by decide) _ _
  have right0 : a.reg .right=s.reg .right := read_keep _ _ _ (by decide) (by decide) _ _
  have eq0 : a.reg .equal=s.reg .equal := read_keep _ _ _ (by decide) (by decide) _ _
  have left : b.reg .left=jump w (s.reg .left) :=
    (read_keep _ _ _ (by decide) (by decide) _ _).trans left0
  have right : b.reg .right=jump w (s.reg .right) := (read_ptr _ _ (by decide) _ _).trans (congrArg _ right0)
  have eq : b.reg .equal=s.reg .equal := (read_keep _ _ _ (by decide) (by decide) _ _).trans eq0
  have lb : b.reg .lbit=(digit w (s.reg .left)).toNat :=
    (read_keep _ _ _ (by decide) (by decide) _ _).trans (read_flag _ _ (by decide) _ _)
  have rb : b.reg .rbit=(digit w (s.reg .right)).toNat :=
    (read_flag _ _ (by decide) _ _).trans (congrArg (fun z=>(digit w z).toNat) right0)
  have out : b.out=s.out := (read_out _ _ _ _).trans (read_out _ _ _ _)
  dsimp only
  rw [show compareTick.run w s=differs.run w b from rfl,differs_run]
  cases l:digit w (s.reg .left) <;> cases r:digit w (s.reg .right) <;>
    simp [lb,rb,l,r,left,right,eq,out]

private theorem safeTick : Reg.tick∉compareTick.changed := by decide

def scanDigits := forInput .tick compareTick safeTick

set_option maxHeartbeats 1500000 in
theorem scanDigits_correct (w : Word) (b : Bank Reg) :
    (0<(scanDigits.run w b).reg .equal ↔ 0<b.reg .equal ∧ remaining w (b.reg .left)=remaining w (b.reg .right)) ∧
      (scanDigits.run w b).out=b.out := by
  let I (j : ℕ) (s : Bank Reg) := s.out=b.out ∧
      (remaining w (s.reg .left)=0 ∨ j≤s.reg .left) ∧
      (remaining w (s.reg .right)=0 ∨ j≤s.reg .right) ∧
      ((0<s.reg .equal ∧ remaining w (s.reg .left)=remaining w (s.reg .right)) ↔
        0<b.reg .equal ∧ remaining w (b.reg .left)=remaining w (b.reg .right))
  have all := forInput_invariant .tick compareTick safeTick w b I (by simp only [I,updated_reg,updated_out,reduceCtorEq,if_false,
    Nat.zero_le,or_true,iff_self,and_self]) (by
    intro j hj s start
    obtain ⟨o,l,r,match_⟩ := start
    obtain ⟨ls,rs,eq,out⟩ := one_tick w s
    simp only [I,updated_reg,updated_out,reduceCtorEq,if_false,ls,rs,eq]
    refine ⟨out.trans o,progressed w _ j l,progressed w _ j r,?_⟩
    rw [←match_,remaining_step w (s.reg .left),remaining_step w (s.reg .right),part_eq]
    tauto)
  let t:=scanDigits.run w b
  obtain ⟨out,hl,hr,eq⟩ : I w.length t := all
  have end_ (i : ℕ) : remaining w i=0 ∨ w.length≤ i → remaining w i=0 := by
    rintro (z|hz)
    · exact z
    · simp [remaining,List.drop_eq_nil_of_le hz,BinarySATGrammar.address,BinarySATGrammar.digits]
  rw [end_ _ hl,end_ _ hr] at eq
  exact ⟨by simpa using eq,out⟩

def prepare (a b : Port) := seq (clone (.ptr a) .left (by simp))
  (seq (clone (.ptr b) .right (by simp)) (seq (inc .left) (seq (inc .right) (put .equal true))))

def equalName (a b : Port) := seq (prepare a b) scanDigits

theorem equalName_correct (a b : Port) (w : Word) (s : Bank Reg) :
    (0<((equalName a b).run w s).reg .equal ↔
      remaining w (min (s.reg (.ptr a)) w.length+1)=remaining w (min (s.reg (.ptr b)) w.length+1)) ∧
      ((equalName a b).run w s).out=s.out := by
  have h:=scanDigits_correct w ((prepare a b).run w s)
  simpa [equalName,prepare,seq,clone,inc] using h

end PhysicalPnp.RingTapeSource.Machine
