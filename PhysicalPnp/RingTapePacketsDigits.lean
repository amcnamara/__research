import PhysicalPnp.RingTapeCursors
import PhysicalPnp.RingTapePackets

/-! A bounded unary coordinate is printed in canonical little-endian binary.
Successive division by two uses only equality/order of unary cursors and
increments. The program reads the ordinary raw tape to clock both loops. -/
namespace PhysicalPnp.RingTapePackets.Binary
open HistoryWriter HistoryWriter.Stream RingTape

inductive Reg | input | key | zero | value | half | odd | tick | rounds
  deriving Fintype, DecidableEq

private theorem get_set (s : Bank Reg) (r : Reg) (v : ℕ) (i : Reg) :
    (Stream.set s r v).reg i=if i=r then v else s.reg i := by
  simp [Stream.set,Function.update_apply]

private theorem out_set (s : Bank Reg) (r : Reg) (v : ℕ) : (Stream.set s r v).out=s.out := rfl

private theorem right (w : Word) (s : Bank Reg) (r r' : Reg) :
    (view w s r).right (some r')=decide (s.reg r<s.reg r') := rfl

def less (r r' : Reg) (y n : Program Reg) := branch r (fun v=>v.right (some r')) y n

private theorem less_run (r r' : Reg) (y n : Program Reg) (w : Word) (s : Bank Reg) :
    (less r r' y n).run w s = if s.reg r<s.reg r' then y.run w s else n.run w s := by
  simp [less,branch,right]

def tick : Program Reg := less .tick .value
  (less .zero .odd (seq (clear .odd) (inc .half)) (inc .odd)) skip

def divide : Program Reg := seq (clear .half) <| seq (clear .odd) <|
  forInput .tick tick (by decide)

private theorem division (x : Word) (s : Bank Reg) (v : ℕ) (stored:s.reg .value=v)
    (bound:v≤x.length) (z:s.reg .zero=0) :
    let t:=divide.run x s
    t.reg .half=v/2 ∧ t.reg .odd=v%2 ∧ t.reg .zero=0 ∧ t.out=s.out := by
  let I (j : ℕ) (t : Bank Reg) :=
    t.reg .tick=j ∧ t.reg .value=v ∧ t.reg .zero=0 ∧ t.reg .half=min j v / 2 ∧
      t.reg .odd=min j v % 2 ∧ t.out=s.out
  let a:=Stream.set (Stream.set s .half 0) .odd 0
  have loop:=forInput_invariant Reg.tick tick (by decide) x a I (by
    simp [I,a,get_set,out_set,stored,z]) (by
    intro j _ q hq
    obtain ⟨at_,nv,nz,qv,od,oo⟩:=hq
    by_cases before : j<v
    · have m : min j v=j:=min_eq_left before.le
      have m' : min (j+1) v=j+1:=min_eq_left before
      rw [m] at qv od
      by_cases bit : 0<j%2
      · simp [I,tick,less_run,seq,clear,inc,get_set,out_set,at_,nv,nz,before,od,bit,qv,oo,m']
        omega
      · simp [I,tick,less_run,seq,clear,inc,get_set,out_set,at_,nv,nz,before,od,bit,qv,oo,m']
        omega
    · have m : min j v=v:=min_eq_right (by omega)
      have m' : min (j+1) v=v:=min_eq_right (by omega)
      simp [I,tick,less_run,skip,get_set,out_set,at_,nv,nz,before,od,qv,oo,m,m'])
  obtain ⟨_,_,h0,h1,h2,h3⟩:=loop
  exact ⟨by simpa only [min_eq_right bound] using h1,by simpa only [min_eq_right bound] using h2,h0,h3⟩

def digit : Program Reg := seq divide <| seq (emit true) <|
  seq (less .zero .odd (emit true) (emit false)) (clone .half .value (by decide))

private theorem digit_run (x : Word) (s : Bank Reg) (v : ℕ) (stored:s.reg .value=v)
    (bound:v≤x.length) (z:s.reg .zero=0) :
    let t:=digit.run x s
    t.reg .value=v/2 ∧ t.reg .zero=0 ∧ t.out=s.out++[true,decide (0<v%2)] := by
  obtain ⟨q,odd,z',out⟩:=division x s v stored bound z
  have h:v/2≤x.length:= (Nat.div_le_self _ _).trans bound
  by_cases pos : 0<v%2 <;>
    simp only [digit,seq,emit,less_run,clone,push,get_set,out_set,q,odd,z',out,
      min_eq_left h,Reg.noConfusion,ite_true,ite_false,decide_eq_true_eq,
      List.append_assoc,List.singleton_append] <;> simp [pos,get_set,out_set,z',q,h,min_eq_left h]

def whenPositive := less .zero .value digit skip

def printKey : Program Reg := seq (clear .zero) <| seq (clone .key .value (by decide)) <|
  seq (forInput .rounds whenPositive (by decide)) (emit false)

private theorem bit_field (v : ℕ) (h:0<v) :
    field v=[true,decide (0<v%2)]++field (v/2) := by
  have repr : v=Nat.bit (decide (0<v%2)) (v/2) := by
    by_cases p:0<v%2 <;> simp [Nat.bit,p] <;> omega
  have dig:=Nat.bits_append_bit (v/2) (decide (0<v%2)) (by intro hz;apply decide_eq_true;omega)
  change BinarySATRaw.digitsCode v.bits=_
  rw [show v.bits=decide (0<v%2)::(v/2).bits from (congrArg Nat.bits repr).trans dig]
  rfl

theorem printKey_output (x : Word) (s : Bank Reg) (small:s.reg .key≤x.length) :
    (printKey.run x s).out=s.out++field (s.reg .key) := by
  let start:=Stream.set (Stream.set s .zero 0) .value (min (s.reg .key) x.length)
  let I (i : ℕ) (a : Bank Reg) := a.reg .value≤x.length-i ∧ a.reg .zero=0 ∧
    a.out++field (a.reg .value)=s.out++field (s.reg .key)
  have loop:=forInput_invariant Reg.rounds whenPositive (by decide) x start I (by
    simp [start,I,get_set,out_set,min_eq_left small,small]) (by
    intro i hi a ha
    obtain ⟨bound,z,printed⟩:=ha
    by_cases pos:0<a.reg .value
    · obtain ⟨q,zero_,out⟩:=digit_run x a _ rfl (by omega) z
      have word:=bit_field (a.reg .value) pos
      simp only [I,whenPositive,less_run,z,pos,ite_true,get_set,out_set] at *
      refine ⟨?_,?_,?_⟩
      · simp [q];omega
      · simpa using zero_
      · simpa [out,q,List.append_assoc,←word] using printed
    · have eq:a.reg .value=0:=by omega
      simp [I,whenPositive,less_run,z,pos,skip,get_set,out_set,eq] at printed ⊢
      exact printed)
  obtain ⟨final,_,out⟩:=loop
  have eq:((forInput .rounds whenPositive (by decide)).run x start).reg .value=0 := by omega
  rw [eq,show field 0=[false] by simp [field,BinarySATRaw.digitsCode];rfl] at out
  exact out

end PhysicalPnp.RingTapePackets.Binary
