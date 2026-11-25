import PhysicalPnp.IncidenceBagColorSATBits
import PhysicalPnp.HistoryWriterStreamCompiler

/-! A fixed finite graph for emitting the actual little-endian endpoint fields
of the graph file. Positions are unary cursor marks on a single native tape.
A forward scan alternately skips and increments the quotient cursor. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Native

open HistoryWriter.Stream
open HistoryWriter.Stream.Tape

inductive Reg | address | width | digit | scan | half (tag : Bool)
  deriving Fintype,DecidableEq

abbrev Phase := Option Bool

def src : Phase→Reg | none=>.address | some b=>.half b
def dstTag : Phase→Bool | none=>false | some b=>!b
def dst (p : Phase) := Reg.half (dstTag p)

@[simp] private theorem dst_ne_src (p : Phase) : dst p≠src p := by
  cases p with | none=>decide | some t=>cases t <;> decide
@[simp] private theorem src_ne_scan (p : Phase) : src p≠.scan := by cases p <;> simp [dst,src]
@[simp] private theorem src_ne_digit (p : Phase) : src p≠.digit := by cases p <;> simp [dst,src]
@[simp] private theorem dst_ne_scan (p : Phase) : dst p≠.scan := by cases p <;> simp [dst,src]

inductive State | start | guard (p : Phase) | clear (p : Phase) | rewind (p : Phase)
  | count (p : Phase) (odd : Bool) | inc (p : Phase) | put (p : Phase) (bit : Bool)
  deriving Fintype,DecidableEq

def graph : Graph Reg State
  | .start=>.point .digit fun _=>.reset (some (.guard none))
  | .guard p=>.point .digit fun v=>if v.right (some .width) then .bump (some (.clear p)) else .stay none
  | .clear p=>.point (dst p) fun _=>.reset (some (.rewind p))
  | .rewind p=>.point .scan fun _=>.reset (some (.count p false))
  | .count p odd=>.point .scan fun v=>
    if v.right (some (src p)) then .bump (some (if odd then .inc p else .count p true))
    else .stay (some (.put p odd))
  | .inc p=>.point (dst p) fun _=>.bump (some (.count p false))
  | .put p bit=>.emit bit (some (.guard (some (dstTag p))))

private def stage (b : Bank Reg) (p : Phase) (i h : ℕ) : Bank Reg :=
  HistoryWriter.Stream.set (HistoryWriter.Stream.set b (dst p) h) .scan i

@[simp] private theorem stage_scan (b : Bank Reg) (p : Phase) (i h : ℕ) : (stage b p i h).reg .scan=i := by
  simp [stage,HistoryWriter.Stream.set]

@[simp] private theorem stage_dst (b : Bank Reg) (p : Phase) (i h : ℕ) : (stage b p i h).reg (dst p)=h := by
  simp [stage,HistoryWriter.Stream.set,Function.update_of_ne]

@[simp] private theorem stage_src (b : Bank Reg) (p : Phase) (i h : ℕ) : (stage b p i h).reg (src p)=b.reg (src p) := by
  simp [stage,HistoryWriter.Stream.set,Function.update_of_ne,(dst_ne_src p).symm]

@[simp] private theorem stage_scan_set (b : Bank Reg) (p : Phase) (i h j : ℕ) :
    HistoryWriter.Stream.set (stage b p i h) .scan j=stage b p j h := by simp [stage,HistoryWriter.Stream.set,Function.update_idem]

@[simp] private theorem stage_dst_set (b : Bank Reg) (p : Phase) (i h j : ℕ) :
    HistoryWriter.Stream.set (stage b p i h) (dst p) j=stage b p i j := by
  unfold stage HistoryWriter.Stream.set
  congr 1
  rw [Function.update_comm (dst_ne_scan p).symm,Function.update_idem]

private def odd (i : ℕ) := decide (i%2=1)

private theorem one {x : Word} {b c : Bank Reg} {q : State} {p : Option State}
    (eq : next x b (graph q)=(p,c)) : Path graph x (some q) b 1 p c := by
  apply Path.step; rw [eq]; exact .nil ..

/-- Division runs by actually visiting the unary source once. -/
private theorem count (x : Word) (p : Phase) (b : Bank Reg) (i k : ℕ) (finish : i+k=b.reg (src p)) :
    ∃t≤2*k+1,Path graph x (some (.count p (odd i))) (stage b p i (i/2)) t
      (some (.put p (odd (i+k)))) (stage b p (i+k) ((i+k)/2)) := by
  induction k generalizing i with
  | zero=>
    simp only [Nat.add_zero] at finish ⊢
    refine ⟨1,by decide,one ?_⟩
    simp [graph,next,view,at_,finish]
  | succ k ih=>
    have inside : i<b.reg (src p) := by omega
    have edge : i+1+k=i+(k+1) := by omega
    obtain ⟨u,hu,rest⟩:=ih (i+1) (edge.trans finish)
    rw [edge] at rest
    by_cases parity:i%2=1
    · have old : odd i=true := by simp [odd,parity]
      have new_ : odd (i+1)=false := by simp [odd]; omega
      have half : i/2+1=(i+1)/2 := by omega
      have first : next x (stage b p i (i/2)) (graph (.count p (odd i)))=
          (some (.inc p),stage b p (i+1) (i/2)) := by
        simp [graph,next,view,at_,inside,old]
      have second : next x (stage b p (i+1) (i/2)) (graph (.inc p))=
          (some (.count p (odd (i+1))),stage b p (i+1) ((i+1)/2)) := by simp [graph,next,new_,half]
      exact ⟨1+1+u,by omega,((one first).append (one second)).append rest⟩
    · have old : odd i=false := by simp [odd,parity]
      have new_ : odd (i+1)=true := by simp [odd]; omega
      have half : i/2=(i+1)/2 := by omega
      have first : next x (stage b p i (i/2)) (graph (.count p (odd i)))=
          (some (.count p (odd (i+1))),stage b p (i+1) ((i+1)/2)) := by
        simp [graph,next,view,at_,inside,old,new_,half]
      exact ⟨1+u,by omega,(one first).append rest⟩

private def current (b : Bank Reg) (p : Phase) := b.reg (src p)
private def bumped (b : Bank Reg) := HistoryWriter.Stream.set b .digit (b.reg .digit+1)
private def after (b : Bank Reg) (p : Phase) :=
  push (stage (bumped b) p (current b p) (current b p/2)) (odd (current b p))

@[simp] private theorem after_src (b : Bank Reg) (p : Phase) :
    current (after b p) (some (dstTag p))=current b p/2 := by
  change (stage (bumped b) p (current b p) (current b p/2)).reg (dst p)=_
  simp

@[simp] private theorem after_digit (b : Bank Reg) (p : Phase) : (after b p).reg .digit=b.reg .digit+1 := by
  simp [after,bumped,stage,push,HistoryWriter.Stream.set,dst,Function.update_of_ne]

@[simp] private theorem after_width (b : Bank Reg) (p : Phase) : (after b p).reg .width=b.reg .width := by
  simp [after,bumped,stage,push,HistoryWriter.Stream.set,dst,Function.update_of_ne]

@[simp] private theorem after_address (b : Bank Reg) (p : Phase) : (after b p).reg .address=b.reg .address := by
  simp [after,bumped,stage,push,HistoryWriter.Stream.set,dst,Function.update_of_ne]

@[simp] private theorem after_out (b : Bank Reg) (p : Phase) : (after b p).out=b.out++[odd (current b p)] := rfl

private theorem digit (x : Word) (p : Phase) (b : Bank Reg) (room : b.reg .digit<b.reg .width) :
    ∃t≤2*current b p+5,Path graph x (some (.guard p)) b t (some (.guard (some (dstTag p)))) (after b p) := by
  let a:=current b p
  have setup : Path graph x (some (.guard p)) b 3 (some (.count p false)) (stage (bumped b) p 0 0) := by
    apply Path.step
    simp only [graph,next,view,at_,decide_eq_true_eq,if_pos room]
    apply Path.step; apply Path.step; exact .nil ..
  have size : 0+a=(bumped b).reg (src p) := by simp [a,current,bumped,HistoryWriter.Stream.set,Function.update_of_ne]
  obtain ⟨u,hu,divide⟩:=count x p (bumped b) 0 a size
  simp only [Nat.zero_add] at divide
  have finish : Path graph x (some (.put p (odd a))) (stage (bumped b) p a (a/2)) 1
      (some (.guard (some (dstTag p)))) (after b p) := one rfl
  exact ⟨3+u+1,by dsimp [a] at hu; omega,(setup.append divide).append finish⟩

private theorem fields (x : Word) (p : Phase) (b : Bank Reg) (k : ℕ) (end_ : b.reg .digit+k=b.reg .width) :
    ∃t≤4*current b p+5*k+1,∃c,Path graph x (some (.guard p)) b t none c ∧
      c.out=b.out++Emit.digits k (current b p) ∧ c.reg .address=b.reg .address ∧ c.reg .width=b.reg .width := by
  induction k generalizing p b with
  | zero=>
    have no : ¬b.reg .digit<b.reg .width := by omega
    exact ⟨1,by omega,b,one (by simp [graph,next,view,at_,no]),by simp [Emit.digits],rfl,rfl⟩
  | succ k ih=>
    obtain ⟨s,hs,oneDigit⟩:=digit x p b (by omega)
    obtain ⟨t,ht,c,path,out,addr,width⟩:=ih (some (dstTag p)) (after b p) (by simp; omega)
    rw [after_src] at ht
    refine ⟨s+t,by omega,c,oneDigit.append path,?_,addr.trans (after_address b p),width.trans (after_width b p)⟩
    simpa [Emit.digits,odd,Nat.shiftRight_eq_div_pow,List.append_assoc] using out

/-- One invocation preserves the public address and width and appends the
exact field at the current output cursor. Scratch cursors may start anywhere. -/
theorem endpoint (x : Word) (b : Bank Reg) :
    ∃t≤4*b.reg .address+5*b.reg .width+2,∃c,Path graph x (some .start) b t none c ∧
      c.out=b.out++Emit.digits (b.reg .width) (b.reg .address) ∧
      c.reg .address=b.reg .address ∧ c.reg .width=b.reg .width := by
  let begun:=HistoryWriter.Stream.set b .digit 0
  obtain ⟨t,ht,c,path,out,addr,width⟩:=fields x none begun (b.reg .width) (by simp [begun,HistoryWriter.Stream.set,Function.update_of_ne])
  have enter : Path graph x (some .start) b 1 (some (.guard none)) begun := one rfl
  refine ⟨1+t,?_,c,enter.append path,?_,?_,?_⟩
  · simp [current,src,begun,HistoryWriter.Stream.set,Function.update_of_ne] at ht
    omega
  · simpa [begun,HistoryWriter.Stream.set,current,src,Function.update_of_ne] using out
  · simpa [begun,HistoryWriter.Stream.set,Function.update_of_ne] using addr
  · simpa [begun,HistoryWriter.Stream.set,Function.update_of_ne] using width

/-- Actual single-head transitions from the prepared cursor layout back to
the origin, ready for a caller. The raw input and output position are retained. -/
theorem native_endpoint (x : Word) (b : Bank Reg) (h : ℕ) (bound : Bounded b h) :
    let T:=4*b.reg .address+5*b.reg .width+2
    ∃u≤T*(2*(h+T)+2),∃c,(table graph (some .start)).run (live (memory x b) 0 (.seek (some .start))) u=
        live (memory x c) 0 (.seek none) ∧ c.out=b.out++Emit.digits (b.reg .width) (b.reg .address) ∧
        c.reg .address=b.reg .address ∧ c.reg .width=b.reg .width := by
  obtain ⟨t,ht,c,path,out,addr,width⟩:=endpoint x b
  obtain ⟨u,hu,ran,_⟩:=HistoryWriter.Stream.follows (some .start) path h bound
  exact ⟨u,hu.trans (by gcongr),c,ran,out,addr,width⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Native
