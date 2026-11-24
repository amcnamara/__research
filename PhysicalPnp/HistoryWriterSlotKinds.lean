import PhysicalPnp.HistoryWriterAddress
import PhysicalPnp.HistoryWriterStreamSpans
import Mathlib.Data.List.OfFn

/-! Length-uniform tape enumeration of the five classes of Cook–Levin slots.
The three-bit output at ordinal i identifies the clause block returned by
Address.get at i. The stream has one packet per block, including empty ones. -/
namespace PhysicalPnp.HistoryWriter.SlotKinds

open Stream
open private either from PhysicalPnp.HistoryWriterAddress

inductive Kind | input | boundary | top | transition | output
  deriving Fintype, DecidableEq, Repr

def classes : List Kind := [.input,.boundary,.top,.transition,.output]

def code : Kind→Bool×Bool×Bool
  | .input=>(false,false,false)
  | .boundary=>(false,false,true)
  | .top=>(false,true,false)
  | .transition=>(false,true,true)
  | .output=>(true,false,false)

theorem code_injective : Function.Injective code := by decide

def kind : Address.Role n k w d→Kind
  | .inl _=>.input
  | .inr (.inl _)=>.boundary
  | .inr (.inr (.inl _))=>.top
  | .inr (.inr (.inr (.inl _)))=>.transition
  | .inr (.inr (.inr (.inr _)))=>.output

def width (n k w d : ℕ) : Kind→ℕ
  | .input=>n | .boundary=>w-1 | .top=>2*d+1
  | .transition=>d*((2*d-1)*(k*(k*k))) | .output=>k

private def enumerate {A B : Type} (a : A≃Fin n) (f : A→B) :=
  List.ofFn (fun i=>f (a.symm i))

private theorem enum_either {A B C : Type} (a : A≃Fin m) (b : B≃Fin n) (f : A⊕B→C) :
    enumerate (either a b) f=
      enumerate a (fun i=>f (.inl i))++enumerate b (fun j=>f (.inr j)) := by
  unfold enumerate
  rw [List.ofFn_add]
  simp [either]

theorem ordinal_order (n k w d : ℕ) :
    List.ofFn (fun i=>kind ((Address.address n k w d).symm i))=
      classes.flatMap (fun a=>List.replicate (width n k w d a) a) := by
  change enumerate (Address.address n k w d) kind=_
  simp only [Address.address,enum_either]
  simp only [enumerate,kind,List.ofFn_const,classes,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,width]

abbrev Reg := Kind×Bool

def span (a : Kind) : Spans.Span Reg := ⟨(a,false),(a,true),by simp,code a⟩

def file (n k w d : ℕ) : Word :=
  (List.ofFn (fun i=>kind ((Address.address n k w d).symm i))).flatMap
    (fun a=>Spans.packet (span a))

private theorem repeat_packet (a : Kind) (u : ℕ) :
    (List.replicate u a).flatMap (fun j=>Spans.packet (span j))=
      Spans.copies (Spans.packet (span a)) u := by
  induction u with
  | zero=>rfl
  | succ u ih=>simp [ih,Spans.copies,List.replicate_succ]

theorem file_eq (n k w d : ℕ) : file n k w d=
    classes.flatMap (fun a=>Spans.copies (Spans.packet (span a)) (width n k w d a)) := by
  simp [file,ordinal_order,List.flatMap_assoc,repeat_packet,Function.comp_def]

theorem bit_length (n k w d : ℕ) : (file n k w d).length=3*Address.count n k w d := by
  rw [file]
  have h (ls : List Kind) :
      (ls.flatMap (fun a=>Spans.packet (span a))).length=3*ls.length := by
    induction ls with
    | nil=>rfl
    | cons a ls ih=>simp [Spans.packet,ih,Nat.mul_add,Nat.mul_comm]; omega
  rw [h,List.length_ofFn]

private noncomputable def limits (k : ℕ) (s t : Polynomial ℕ) :
    Kind→Polynomial ℕ×Polynomial ℕ
  | .input=>(0,Polynomial.X)
  | .boundary=>(1,s)
  | .top=>(0,2*t+1)
  | .transition=>(t*Polynomial.C (k^3),2*t^2*Polynomial.C (k^3))
  | .output=>(0,Polynomial.C k)

private noncomputable def settings (k : ℕ) (s t : Polynomial ℕ) : Bounds.Settings Reg :=
  classes.flatMap (fun a=>[((a,false),(limits k s t a).1),((a,true),(limits k s t a).2)])

private noncomputable def initial (k : ℕ) (s t : Polynomial ℕ) (n : ℕ) : Bank Reg :=
  ⟨fun (a,b)=>(if b then (limits k s t a).2 else (limits k s t a).1).eval n,[]⟩

private theorem initial_eq (k : ℕ) (s t : Polynomial ℕ) (n : ℕ) :
    Bounds.install (settings k s t) n (zero Reg)=initial k s t n := by
  have eq (u v : Bank Reg) (hr : u.reg=v.reg) (ho : u.out=v.out) : u=v := by cases u; cases v; congr
  apply eq
  swap
  · rfl
  funext p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [Bounds.install,settings,classes,Stream.set,zero,initial,Function.update_apply]

private theorem transition_width (k d : ℕ) :
    2*d^2*k^3-d*k^3=d*((2*d-1)*(k*(k*k))) := by
  calc
    _ = (2*d)*(d*k^3)-1*(d*k^3) := by rw [one_mul]; congr 1; ring
    _ = (2*d-1)*(d*k^3) := (Nat.sub_mul ..).symm
    _ = _ := by ring

private theorem initial_width (k : ℕ) (s t : Polynomial ℕ) (n : ℕ) (a : Kind) :
    Spans.remaining (span a) (initial k s t n)=width n k (s.eval n) (t.eval n) a := by
  cases a <;> simp [Spans.remaining,span,initial,limits,width,transition_width]

private theorem remaining_other (b : Bank Reg) {a j : Kind} (h : j≠a) :
    Spans.remaining (span j) (Spans.ending (span a) b)=Spans.remaining (span j) b := by
  simp [Spans.remaining,Spans.ending,span,h,Function.update_apply]

private theorem consume (ls : List Kind) (distinct : ls.Nodup) (widths : Kind→ℕ) (b : Bank Reg)
    (loaded : ∀a∈ls,Spans.remaining (span a) b=widths a) :
    (Spans.result (ls.map span) b).out=
      b.out++ls.flatMap (fun a=>Spans.copies (Spans.packet (span a)) (widths a)) ∧
    Spans.ticks (ls.map span) b=(ls.map (fun a=>4*widths a+1)).sum := by
  induction ls generalizing b with
  | nil=>simp [Spans.ticks,Spans.result]
  | cons a ls ih=>
    obtain ⟨out,steps⟩:=ih (List.nodup_cons.mp distinct).2 (Spans.ending (span a) b) (by
      intro j hj
      have ne : j≠a := by rintro rfl; exact (List.nodup_cons.mp distinct).1 hj
      rw [remaining_other b ne,loaded _ (List.mem_cons_of_mem _ hj)])
    constructor
    · change (Spans.result (ls.map span) (Spans.ending (span a) b)).out=_
      rw [out]
      simp [Spans.ending,loaded, List.append_assoc]
    · simp [Spans.ticks,steps,loaded]

noncomputable def clientClock (k : ℕ) (s t : Polynomial ℕ) :=
  4*(Polynomial.X+HistoryCNF.recordPolynomial k s t)+5

/-- One tape machine for all input lengths writes the complete sequence of
block kinds in the ordinal order of the actual verifier tableau. -/
theorem writes (k : ℕ) (s t : Polynomial ℕ) :
    MachineReduction.Writes (fun x=>file x.length k (s.eval x.length) (t.eval x.length)) := by
  let ls:=classes.map span
  let C:=Spans.chain ls
  letI:=C.finiteQ
  apply Bounds.writes (settings k s t) C.code C.start _ (clientClock k s t)
  intro x
  let b:=initial k s t x.length
  obtain ⟨out,steps⟩:=consume classes (by decide) _ b (fun a _=>initial_width k s t x.length a)
  refine ⟨Spans.ticks ls b,?_,Spans.result ls b,?_,?_⟩
  · rw [show Spans.ticks ls b=(classes.map (fun a=>4*width x.length k (s.eval x.length) (t.eval x.length) a+1)).sum from steps]
    have h:=Address.count_bound x.length k (s.eval x.length) (t.eval x.length)
    simp only [Address.count] at h
    simp [classes,width,clientClock,HistoryCNF.recordPolynomial]
    unfold HistoryCNF.recordBound at h
    omega
  · rw [initial_eq]
    exact Spans.emits ls x b
  · rw [file_eq]
    exact out

end PhysicalPnp.HistoryWriter.SlotKinds
