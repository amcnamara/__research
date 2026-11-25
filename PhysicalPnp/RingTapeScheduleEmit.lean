import PhysicalPnp.RingTapeScheduleLookup
import PhysicalPnp.RingTapeTriplesBurst

/-! Twenty-one unary fields describe the seven new stations. At the old
ring seam the next station wraps to zero. All other instructions consist
of a sevenfold unary burst followed by a fixed lane offset. -/
namespace PhysicalPnp.RingTapeSchedule
open RingTape HistoryWriter HistoryWriter.Stream
open SharingCircle (Order)

inductive Base | here | rail | copy | inverse deriving DecidableEq
def Base.reg : Base→Work | .here=>.target | .rail=>.rail | .copy=>.copy | .inverse=>.inverse

inductive Addr | atBase (b : Base) (lane : ℕ) | seam

def plan : List Addr :=
  let h:=Addr.atBase .here
  [h 0,h 1,h 3,h 1,h 2,h 0,h 2,h 3,h 1,h 3,h 4,.atBase .inverse 6,
   h 4,h 5,h 2,h 5,h 6,.atBase .copy 5,h 6,.seam,.atBase .rail 4]

def numbers (k n rail copy inverse : ℕ) : List ℕ :=
  let h:=7*k
  [h,h+1,h+3,h+1,h+2,h,h+2,h+3,h+1,h+3,h+4,7*inverse+6,
   h+4,h+5,h+2,h+5,h+6,7*copy+5,h+6,if k+1<n then h+7 else 0,7*rail+4]

private theorem base_sep (b : Base) : w b.reg ≠ w .scratch := by cases b <;> decide

def Addr.program : Addr → Program R
  | .atBase b k=>unaryField (w b.reg) (w .scratch) (base_sep b) 7 k
  | .seam=>lt (w .after_) (w .count) (unaryField (w .target) (w .scratch) (by decide) 7 7)
    (unaryField (w .target) (w .scratch) (by decide) 0 0)

def Addr.value (L : ℕ) (reg : R→ℕ) : Addr→ℕ
  | .atBase b k=>7*min L (reg (w b.reg))+k
  | .seam=>if reg (w .after_)<reg (w .count) then 7*min L (reg (w .target))+7 else 0

theorem Addr.emits (v : Addr) (x : Word) (b : Bank R) :
    v.program.run x b=⟨Function.update b.reg (w .scratch) x.length,b.out++unary (v.value x.length b.reg)⟩ := by
  cases v with
  | atBase arg k=>exact unaryField_run .. 
  | seam=>
    by_cases lt_:b.reg (w .after_)<b.reg (w .count) <;>
      simp [Addr.program,lt_run,lt_,unaryField_run,Addr.value]

private theorem Addr.scratch (v : Addr) (L t : ℕ) (reg : R→ℕ) :
    v.value L (Function.update reg (w .scratch) t)=v.value L reg := by
  cases v with
  | atBase b k=>simp [Addr.value,Function.update_of_ne (base_sep b)]
  | seam=>simp [Addr.value,Function.update_of_ne]

def send : List Addr → Program R | []=>skip | v::vs=>seq v.program (send vs)

theorem send_out (xs : List Addr) (x : Word) (b : Bank R) :
    ((send xs).run x b).out=b.out++keys (xs.map (Addr.value x.length b.reg)) := by
  induction xs generalizing b with
  | nil=>simp [send,skip,keys]
  | cons c cs ih=>
    change ((send cs).run x (c.program.run x b)).out=_
    rw [ih,Addr.emits]
    simp only [Addr.scratch,List.map_cons,keys,List.flatMap_cons,List.append_assoc]
    rw [show Addr.value x.length (Function.update b.reg (w .scratch) x.length)=Addr.value x.length b.reg from funext (fun v=>v.scratch ..)]

theorem send_plan (x : Word) (b : Bank R) (k n e p inv : ℕ)
    (hk:b.reg (w .target)=k) (hn:b.reg (w .count)=n) (he:b.reg (w .rail)=e)
    (hp:b.reg (w .copy)=p) (hi:b.reg (w .inverse)=inv) (hnx:b.reg (w .after_)=k+1)
    (fits:k≤x.length ∧ e≤x.length ∧ p≤x.length ∧ inv≤x.length) :
    ((send plan).run x b).out=b.out++keys (numbers k n e p inv) := by
  obtain ⟨a,c,d,f⟩:=fits
  rw [send_out]
  simp [numbers,plan,Addr.value,Base.reg,hk,hn,he,hp,hi,hnx,min_eq_right a,min_eq_right c,min_eq_right d,min_eq_right f]

def iteration : Program R := lt (w .target) (w .count)
  (seq fetch <| seq (clone (w .target) (w .after_) (by decide)) <| seq (inc (w .after_)) (send plan)) skip

def program := seq census (forInput (w .target) iteration (by decide))

def run (x : Word) := (program.run x (zero R)).out

theorem writes_run : MachineReduction.Writes run := RingTape.writes program

theorem width_le (e p : Order n) (order : List (Fin n)) (perm:order.Perm (List.finRange n)) :
    n≤(input e p order).length := by
  have nrows : order.length=n := by simpa using perm.length_eq
  rw [input_fields]
  apply nrows.ge.trans
  clear nrows perm
  induction order with
  | nil=>simp
  | cons i l ih=>
    simp only [List.length_cons,List.flatMap_cons,List.length_append,unary,RingTapeSource.unary,
      List.length_singleton,List.length_replicate] at *
    omega

theorem iter_yes (e p : Order n) (order : List (Fin n)) (perm:order.Perm (List.finRange n)) (i : Fin n)
    (b : Bank R) (key:b.reg (w .target)=i.val) (count:b.reg (w .count)=n) :
    (iteration.run (input e p order) b).out=b.out++keys (numbers i.val n (e i).val (p i).val (e.symm i).val) := by
  let x:=input e p order
  let f:=fetch.run x b
  have fx:= fetch_value e p order (fun j=>perm.mem_iff.mpr (List.mem_finRange j)) i b key
  obtain ⟨re,co,inv,out⟩:=fx
  have kt : f.reg (w .target)=i.val := (fetch.keeps x b _ (by decide)).trans key
  have cn : f.reg (w .count)=n := (fetch.keeps x b _ (by decide)).trans count
  let a:=Stream.set (Stream.set f (w .after_) (min (f.reg (w .target)) x.length)) (w .after_)
    (min (f.reg (w .target)) x.length+1)
  have cap : n≤x.length:=width_le e p order perm
  have bounds (j : Fin n) : j.val≤x.length:=j.isLt.le.trans cap
  have h:=send_plan x a i.val n (e i).val (p i).val (e.symm i).val
    (by simp [a,kt]) (by simp [a,cn]) (by simp [a,re,f,x]) (by simp [a,co,f,x]) (by simp [a,inv,f,x])
    (by simp [a,kt,min_eq_left (bounds i)]) ⟨bounds _,bounds _,bounds _,bounds _⟩
  rw [show iteration.run (input e p order) b=(send plan).run x a by
    simp [iteration,lt_run,key,count,i.isLt,seq,inc,clone,a,f,x]]
  exact h.trans (by simp [a,f,x,out])

end PhysicalPnp.RingTapeSchedule
