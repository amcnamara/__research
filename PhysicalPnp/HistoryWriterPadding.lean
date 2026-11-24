import PhysicalPnp.UnaryClock
import PhysicalPnp.HistoryWriterComposition
import PhysicalPnp.BinarySATLiteralWriter

/-! A uniform polynomial-length output sweep. A native polynomial deadline
machine places its head at p(n). The wrapper preserves the raw input track,
installs the output delimiter at that position, and prints one bit per cell
on its way home. The same finite transition table serves every n. -/

namespace PhysicalPnp.HistoryWriter.Padding

open ConeLoader MachineReduction

inductive Mode (q : ℕ) | boot | sim (i : Fin (q+1)) | finish | paint
  deriving Fintype

structure Cell (a : ℕ) where
  work : Symbol a
  raw : Mark
  origin : Bool
  out : Mark
  deriving Fintype

private def phase : Control q → Mode q
  | .live i => .sim i
  | .halt _ => .finish

private def home {q : ℕ} (c : Cell a) (mark : Mark) : Instr (Mode q) (Cell a) :=
  if c.origin then ⟨.stay,.inr true,{c with out:=mark}⟩
  else ⟨.left,.inl .paint,{c with out:=mark}⟩

def table (C : Machine) (g : Mark→Bool) : Table (Mode C.extraStates) (Cell C.workSymbols) where
  start := .boot
  input m := ⟨.inl m,m,false,.blank⟩
  act
    | .boot,c => ⟨.stay,.inl (.sim 0),{c with origin:=true}⟩
    | .sim i,c =>
      let a := C.transition i c.work
      ⟨a.move,.inl (phase a.control),{c with work:=a.write}⟩
    | .finish,c => home c .delimiter
    | .paint,c => home c (.bit (g c.raw))

private def mem (w : ℤ→Symbol a) (raw out : ℤ→Mark) (j : ℤ) : Cell a :=
  ⟨w j,raw j,decide (j=0),out j⟩

private def lifted (C : Machine) (raw : ℤ→Mark) (c : C.Config) :
    Frame (Mode C.extraStates) (Cell C.workSymbols) :=
  ⟨c.pos,.inl (phase c.control),mem c.tape raw (fun _=>.blank)⟩

private theorem boot (C : Machine) (g : Mark→Bool) (x : Word) :
    (table C g).step ((table C g).initial x)=lifted C (layout x []) (C.initial x []) := by
  simp only [Table.step,Table.initial,table,lifted,Machine.initial,phase,Direction.offset,zero_add]
  congr 1
  funext j
  by_cases h : j=0 <;>
    simp [Table.step,Table.initial,table,lifted,mem,Function.update_apply,h,Machine.initial,Function.comp_def]

private theorem simulate (C : Machine) (g : Mark→Bool) (raw : ℤ→Mark) (c : C.Config) {i : Fin (C.extraStates+1)}
    (live : c.control=.live i) :
    (table C g).step (lifted C raw c) = lifted C raw (C.step c) := by
  cases c with | mk p q w =>
    change q=.live i at live
    subst q
    simp only [Table.step,lifted,phase,table,mem,Machine.step,Machine.action]
    congr 1
    funext j
    by_cases h : j=p <;> simp [mem,Function.update_apply,h]

private theorem simulation (C : Machine) (g : Mark→Bool) (x : Word) (k : ℕ)
    (before : ∀j<k,∃i,(C.run (C.initial x []) j).control=.live i) :
    (table C g).run ((table C g).initial x) (1+k)=lifted C (layout x []) (C.run (C.initial x []) k) := by
  induction k with
  | zero => exact boot C g x
  | succ k ih =>
    obtain ⟨i,h⟩ := before k (by omega)
    change (table C g).step ((table C g).run _ (1+k))=_
    rw [ih (fun j hj=>before j (by omega)),simulate C g _ _ h]; rfl

/-- The produced word may retain raw bits, change them by a fixed unary
Boolean map, or ignore the input contents entirely. -/
def window (g : Mark→Bool) (n : ℕ) (x : Word) : Word :=
  List.ofFn (fun i : Fin n=>g (layout x [] i.val))

private def tail (g : Mark→Bool) (raw : ℤ→Mark) (n lo : ℕ) (i : ℤ) : Mark :=
  if i=(n:ℤ) then .delimiter else if (lo:ℤ)≤i ∧ i<(n:ℤ) then .bit (g (raw i)) else .blank

private theorem delimiter (g : Mark→Bool) (raw : ℤ→Mark) (n : ℕ) :
    Function.update (fun _ : ℤ=>Mark.blank) (n:ℤ) .delimiter = tail g raw n n := by
  funext i
  have z : ¬((n:ℤ)≤i ∧ i<(n:ℤ)) := by omega
  by_cases h : i=(n:ℤ) <;> simp [Function.update_apply,tail,h,z]

private theorem put (g : Mark→Bool) (raw : ℤ→Mark) {i n : ℕ} (bound : i<n) :
    Function.update (tail g raw n (i+1)) (i:ℤ) (.bit (g (raw i)))=tail g raw n i := by
  funext j
  by_cases h : j=(i:ℤ)
  · subst j; simp [tail,bound,Nat.ne_of_lt bound]
  · have eq : (i:ℤ)+1≤j ↔ (i:ℤ)≤j := by omega
    simp [tail,Function.update_of_ne h,eq]

private theorem out_update (w : ℤ→Symbol a) (raw out : ℤ→Mark) (i : ℤ) (m : Mark) :
    Function.update (mem w raw out) i {(mem w raw out i) with out:=m} =
      mem w raw (Function.update out i m) := by
  funext j
  by_cases h : j=i <;> simp [mem,Function.update_apply,h]

private theorem run_head (P : Table Q A) (c : Frame Q A) (u : ℕ) :
    P.run c (u+1)=P.run (P.step c) u := by
  simpa only [Nat.one_add,Table.run] using P.run_add c 1 u

private theorem fill (C : Machine) (g : Mark→Bool) (w : ℤ→Symbol C.workSymbols) (raw : ℤ→Mark)
    (i n : ℕ) (bound : i<n) :
    (table C g).run ⟨(i:ℤ),.inl .paint,mem w raw (tail g raw n (i+1))⟩ (i+1)=
      ⟨0,.inr true,mem w raw (tail g raw n 0)⟩ := by
  induction i with
  | zero =>
    rw [Table.run,Table.run]
    simp only [Table.step,table,home,mem,Int.natCast_zero,decide_true,if_true,Direction.offset,add_zero]
    congr 1
    exact (out_update w raw _ 0 _).trans (congrArg (mem w raw) (put g raw bound))
  | succ i ih =>
    rw [run_head]
    have next : (table C g).step ⟨((i+1:ℕ):ℤ),.inl .paint,mem w raw (tail g raw n (i+1+1))⟩ =
        ⟨(i:ℤ),.inl .paint,mem w raw (tail g raw n (i+1))⟩ := by
      simp only [Table.step,table,home]
      rw [if_neg (by simp [mem]; omega)]
      congr 1
      · simp [Direction.offset]
      · exact (out_update w raw _ _ _).trans (congrArg (mem w raw) (put g raw bound))
    rw [next]
    exact ih (by omega)

private theorem sweep (C : Machine) (g : Mark→Bool) (w : ℤ→Symbol C.workSymbols) (raw : ℤ→Mark)
    (n : ℕ) :
    (table C g).run ⟨(n:ℤ),.inl .finish,mem w raw (fun _=>.blank)⟩ (n+1)=
      ⟨0,.inr true,mem w raw (tail g raw n 0)⟩ := by
  cases n with
  | zero =>
    rw [Table.run,Table.run]
    simp only [Table.step,table,home,mem,Int.natCast_zero,decide_true,if_true,Direction.offset,add_zero]
    congr 1
    exact (out_update w raw _ 0 _).trans (congrArg (mem w raw) (delimiter g raw 0))
  | succ n =>
    rw [run_head]
    have next : (table C g).step ⟨((n+1:ℕ):ℤ),.inl .finish,mem w raw (fun _=>.blank)⟩ =
        ⟨(n:ℤ),.inl .paint,mem w raw (tail g raw (n+1) (n+1))⟩ := by
      simp only [Table.step,table,home]
      rw [if_neg (by simp [mem]; omega)]
      congr 1
      · simp [Direction.offset]
      · exact (out_update w raw _ _ _).trans (congrArg (mem w raw) (delimiter g raw _))
    rw [next]
    exact fill C g w raw n (n+1) (by omega)

private theorem complete (g : Mark→Bool) (x : Word) (n : ℕ) :
    tail g (layout x []) n 0=layout (window g n x) [] := by
  funext i
  by_cases neg : i<0
  · have h : i≠(n:ℤ) := by omega
    simp [tail,layout,neg,h,not_le.mpr neg]
  have pos : 0≤i := by omega
  by_cases lt : i<(n:ℤ)
  · have rank : i.toNat<n := by omega
    have h : i.toNat<((window g n x).map Mark.bit).length := by simpa [window] using rank
    have v : (window g n x)[i.toNat]'(by simpa [window] using rank) = g (layout x [] i) := by
      simp [window,Int.toNat_of_nonneg pos]
    simp only [tail,Int.natCast_zero,if_neg (ne_of_lt lt),if_pos (And.intro pos lt),layout,if_neg neg,
      List.map_nil,List.append_nil,List.getElem?_append_left h,List.getElem?_eq_getElem h,
      List.getElem_map,Option.getD_some]
    simpa [layout,neg] using congrArg Mark.bit v.symm
  by_cases eq : i=(n:ℤ)
  · subst i
    have h : ((window g n x).map Mark.bit).length≤n := by simp [window]
    simp [tail,layout,window,neg,List.getElem?_append_right h]
  · have h : ((window g n x).map Mark.bit ++ [Mark.delimiter]).length≤i.toNat := by
      simp [window]; omega
    simp [tail,layout,neg,pos,lt,eq,List.getElem?_eq_none h]

open private first_halt from PhysicalPnp.MachineReduction
open private readSymbol from PhysicalPnp.ConeLoaderTable

/-- The runtime of the located endpoint plus two setup transitions and the
one-way return sweep bounds the complete native writer. -/
theorem writes (p : Polynomial ℕ) (g : Mark→Bool) :
    Writes (fun x=>window g (p.eval x.length) x) := by
  obtain ⟨C,b,locate⟩ := UnaryClock.polynomial_deadline p
  let P := table C g
  let states := Fintype.equivFin (Mode C.extraStates)
  let alphabet := Fintype.equivFin (Cell C.workSymbols)
  let M := P.machine states alphabet
  let display : Symbol M.workSymbols→Mark := fun a=>(readSymbol P alphabet a).out
  refine ⟨M,display,b+p+2,rfl,?_⟩
  intro x
  let n := p.eval x.length
  obtain ⟨u,within,v,stopped,position⟩ := locate x
  obtain ⟨k,hk,same,before⟩ := first_halt C (C.initial x []) u stopped
  have h := simulation C g x k before
  rw [same] at h
  let c := C.run (C.initial x []) u
  have ready : lifted C (layout x []) c =
      ⟨(n:ℤ),.inl .finish,mem c.tape (layout x []) (fun _=>.blank)⟩ := by
    change c.control=.halt v at stopped
    change c.pos=(n:ℤ) at position
    simp [lifted,stopped,position,phase]
  have end_ : P.run (P.initial x) ((1+k)+(n+1))=
      ⟨0,.inr true,mem c.tape (layout x []) (layout (window g n x) [])⟩ := by
    rw [Table.run_add,h,ready,sweep,complete]
  have view := P.view_run states alphabet (M.initial x []) ((1+k)+(n+1))
  rw [P.view_initial] at view
  refine ⟨_,?_,true,P.machine_halts states alphabet x _ _ (congrArg Frame.ctrl end_),
    (P.machine_pos states alphabet x _).trans (congrArg Frame.pos end_),?_⟩
  · simp [Polynomial.eval_add,n]; omega
  · funext i; exact congrArg (fun f=>(Frame.tape f i).out) (view.trans end_)

/-- Allocate a unary work word of an arbitrary natural-coefficient polynomial length. -/
theorem unary (p : Polynomial ℕ) (b : Bool) : Writes (fun x=>List.replicate (p.eval x.length) b) := by
  simpa [window,List.ofFn_const] using writes p (fun _=>b)

def bitOr (b : Bool) : Mark→Bool
  | .bit a => a
  | _ => b

private theorem bit_at (x : Word) (i : ℕ) (b : Bool) :
    bitOr b (layout x [] i) = x[i]?.getD b := by
  have pos : ¬(i:ℤ)<0 := by omega
  by_cases h : i<x.length
  · have hm : i<(x.map Mark.bit).length := by simpa using h
    simp [layout,pos,List.getElem?_append_left hm,List.getElem?_eq_getElem h,bitOr]
  have hm : (x.map Mark.bit).length≤i := by simp; omega
  by_cases e : i=x.length
  · subst i; simp [layout,pos,List.getElem?_append_right hm,bitOr]
  · have far : (x.map Mark.bit ++ [Mark.delimiter]).length≤i := by simp; omega
    simp [layout,pos,List.getElem?_eq_none far,List.getElem?_eq_none (by omega : x.length≤i),bitOr]

/-- Preserve the entire input and fill its newly allocated suffix with b. -/
theorem padded (p : Polynomial ℕ) (b : Bool) (fits : ∀n,n≤p.eval n) :
    Writes (fun x=>x ++ List.replicate (p.eval x.length-x.length) b) := by
  have eq (x : Word) : window (bitOr b) (p.eval x.length) x = x ++ List.replicate (p.eval x.length-x.length) b := by
    apply List.ext_getElem
    · simp [window,Nat.add_sub_of_le (fits x.length)]
    · intro i hi hj
      by_cases h : i<x.length
      · simp [window,bit_at,List.getElem_append_left h,List.getElem?_eq_getElem h]
      · have ge : x.length≤i := by omega
        simp [window,bit_at,List.getElem_append_right ge,List.getElem?_eq_none ge]
  simpa only [eq] using writes p (bitOr b)

/-- Feed the polynomial workspace directly to the verified binary literal writer. -/
theorem framed (p : Polynomial ℕ) (pad sign : Bool) (fits : ∀n,n≤p.eval n) :
    Writes (fun x=>BinarySATRaw.literalCode (x ++ List.replicate (p.eval x.length-x.length) pad,sign)) :=
  writes_comp (padded p pad fits) (BinarySATLiteralWriter.writes_literal sign)

end PhysicalPnp.HistoryWriter.Padding
