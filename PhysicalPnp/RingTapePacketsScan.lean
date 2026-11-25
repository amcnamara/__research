import PhysicalPnp.RingTapePacketsRender
import PhysicalPnp.HistoryWriterStreamSpans

/-! Input delimiters and dangling digit tags are handled by the finite tape
scanner. Cursor alignment uses only the stream graph's unary order test. -/
namespace PhysicalPnp.RingTapePackets.Native
open HistoryWriter HistoryWriter.Stream

inductive Scan | tag | digit deriving Fintype

def scan : Graph Cursor Scan
  | .tag => .point .last (fun v=>match v.raw with
    | .bit true => .bump (some .digit) | .bit false => .bump none | _ => .stay none)
  | .digit => .point .last (fun v=>match v.raw with
    | .bit _ => .bump (some .tag) | _ => .stay none)

def bank (a b c d : ℕ) (o : Word) : Bank Cursor := ⟨slots a b c d,o⟩

@[simp] theorem last_loc (a b c d : ℕ) (o:Word) : (bank a b c d o).reg .last=d := rfl

@[simp] theorem set_first (a b c d j : ℕ) (o : Word) :
    Stream.set (bank a b c d o) .first j=bank j b c d o := by
  unfold Stream.set bank
  congr 1; funext r;cases r <;> rfl
@[simp] theorem set_second (a b c d j : ℕ) (o : Word) :
    Stream.set (bank a b c d o) .second j=bank a j c d o := by
  unfold Stream.set bank
  congr 1; funext r;cases r <;> rfl
@[simp] theorem set_third (a b c d j : ℕ) (o : Word) :
    Stream.set (bank a b c d o) .third j=bank a b j d o := by
  unfold Stream.set bank
  congr 1; funext r;cases r <;> rfl
@[simp] theorem set_last (a b c d j : ℕ) (o : Word) :
    Stream.set (bank a b c d o) .last j=bank a b c j o := by
  unfold Stream.set bank
  congr 1; funext r;cases r <;> rfl

private theorem at_bit (a b c : ℕ) (pre s o : Word) (v : Bool) :
    (view (pre++v::s) (bank a b c pre.length o) .last).raw=.bit v := mark_bit pre s v
private theorem at_end (a b c : ℕ) (pre o : Word) :
    (view pre (bank a b c pre.length o) .last).raw=.delimiter := mark_end pre

theorem scan_path (a b c : ℕ) (pre s o : Word) :
    ∃t≤(cut s).1.length+1, Path scan (pre++s) (some .tag) (bank a b c pre.length o) t none
      (bank a b c (pre.length+(cut s).1.length) o) := by
  match s with
  | []=>
    refine ⟨1,by decide,.step ?_⟩
    simp only [List.append_nil,cut,List.length_nil,Nat.add_zero,scan,next,at_end]
    exact .nil _ _
  | false::xs=>
    refine ⟨1,by simp [cut],.step ?_⟩
    simp only [scan,next,at_bit,set_last,last_loc,cut,List.length_singleton]
    exact .nil _ _
  | [true]=>
    refine ⟨2,by decide,.step ?_⟩
    simp only [scan,next,at_bit,set_last,last_loc]
    apply Path.step
    have end_ := at_end a b c (pre++[true]) o
    simp only [List.length_append,List.length_singleton] at end_
    simp only [scan,next,end_,cut,List.length_singleton,last_loc]
    exact .nil _ _
  | true::v::xs=>
    obtain ⟨t,ht,hp⟩:=scan_path a b c (pre++[true,v]) xs o
    have pos := at_bit a b c (pre++[true]) xs o v
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at pos
    refine ⟨t+2,by simp only [cut,List.length_cons];omega,.step ?_⟩
    simp only [scan,next,at_bit,set_last,last_loc]
    apply Path.step
    simp only [scan,next,pos,set_last,last_loc]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_cons,List.length_nil,
      List.length_append,cut,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp

def align (r : Cursor) : Graph Cursor Unit := fun _=>
  .point r (fun v=>if v.right (some .last) then .bump (some ()) else .stay none)

theorem align_path (r : Cursor) (ne:r≠.last) (x : Word) (b : Bank Cursor) (k : ℕ)
    (target:b.reg r+k=b.reg .last) :
    Path (align r) x (some ()) b (k+1) none (Stream.set b r (b.reg .last)) := by
  induction k generalizing b with
  | zero=>
    simp only [Nat.add_zero] at target
    have same : Stream.set b r (b.reg .last)=b := by
      rw [←target];cases b;simp [Stream.set]
    rw [same]
    apply Path.step
    simp only [align,next,view,at_,target,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false]
    exact .nil _ _
  | succ k ih=>
    have lt : b.reg r < b.reg .last := by omega
    apply Path.step
    simp only [align,next,view,at_,lt,decide_true,if_true]
    have back : (Stream.set b r (b.reg r+1)).reg .last=b.reg .last := by
      simp [Stream.set,Function.update_of_ne ne.symm]
    have h:=ih (Stream.set b r (b.reg r+1)) (by
      rw [back]
      change Function.update b.reg r (b.reg r+1) r+k=b.reg .last
      simp only [Function.update_self];omega)
    simpa only [back,Stream.set,Function.update_of_ne ne.symm,Function.update_idem] using h

end PhysicalPnp.RingTapePackets.Native
