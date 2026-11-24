import PhysicalPnp.HistoryWriterPadding

/-! Preparation of a prescribed certificate on the ordinary single-head
tape. The raw track supplies the original delimiter; the polynomial paint
sweep supplies exactly the following certificate cells. Unvisited squares
also decode to their correct original marks. -/
namespace PhysicalPnp.HistoryBoundaryNative

open ConeLoader MachineReduction
open HistoryWriter
open private first_halt front_run front firstCode Linked Linked.mk Linked.control linked_run secondCode
  from PhysicalPnp.MachineReduction
open private readSymbol from PhysicalPnp.ConeLoaderTable
open private simulation Padding.sweep lifted phase mem tail from PhysicalPnp.HistoryWriterPadding

def Prepares (certificate : Word→Word) : Prop :=
  ∃ (E : Machine) (display : Symbol E.workSymbols→Mark) (p : Polynomial ℕ),
    display (.inl .blank)=.blank ∧ ∀x : Word, ∃u≤p.eval x.length,
      let c:=E.run (E.initial x []) u
      c.control=.halt true ∧ c.pos=0 ∧ display ∘ c.tape=layout x (certificate x)

def overlay (raw paint : Mark) : Mark :=
  match raw with
  | .blank=>match paint with | .bit b=>.bit b | _=>.blank
  | m=>m

private theorem natural (x w : Word) (j : ℕ) : layout x w (j:ℤ)=
    ((x.map Mark.bit++[Mark.delimiter]++w.map Mark.bit)[j]?).getD .blank := by
  simp only [layout,if_neg (not_lt.mpr (Int.natCast_nonneg j)),Int.toNat_natCast]

theorem input_mark (x w : Word) (j : Fin x.length) :
    layout x w (j.val:ℤ)=.bit x[j.val] := by
  have hm : j.val<(x.map Mark.bit).length := by simp
  have hp : j.val<(x.map Mark.bit++[Mark.delimiter]).length := by simp; omega
  rw [natural,List.getElem?_append_left hp,List.getElem?_append_left hm,List.getElem?_eq_getElem hm]
  simp

private theorem at_delimiter (x w : Word) : layout x w (x.length:ℤ)=.delimiter := by
  have hp : x.length<(x.map Mark.bit++[Mark.delimiter]).length := by simp
  rw [natural,List.getElem?_append_left hp,List.getElem?_append_right (by simp)]
  simp

theorem past_input (x v : Word) (j : ℕ) (after : x.length<j) :
    layout x v (j:ℤ) = (v.map Mark.bit)[j-(x.length+1)]?.getD .blank := by
  rw [natural,List.getElem?_append_right (by simp; omega)]
  simp

private theorem overlay_layout (x : Word) (w : ℕ) (b : Bool) (i : ℤ) :
    overlay (layout x [] i) (tail (fun _=>b) (layout x []) (x.length+1+w) 0 i)=
      layout x (List.replicate w b) i := by
  by_cases neg : i<0
  · have ne : i≠((x.length+1+w:ℕ):ℤ) := by omega
    simp only [layout,if_pos neg,tail,if_neg ne,Int.natCast_zero,
      if_neg (show ¬(0≤i ∧ i<((x.length+1+w:ℕ):ℤ)) by omega),overlay]
  lift i to ℕ using (le_of_not_gt neg)
  by_cases inside : i<x.length
  · rw [input_mark x [] ⟨i,inside⟩,input_mark x _ ⟨i,inside⟩]; rfl
  by_cases last : i=x.length
  · subst i; rw [at_delimiter,at_delimiter]; rfl
  have past : x.length<i := by omega
  rw [past_input x [] i past,past_input x _ i past]
  simp only [List.map_nil,List.getElem?_nil,Option.getD_none,List.map_replicate,List.getElem?_replicate]
  by_cases painted : i<x.length+1+w
  · have lt : (i:ℤ)<((x.length+1+w:ℕ):ℤ) := by exact_mod_cast painted
    simp only [tail,if_neg (ne_of_lt lt),Int.natCast_zero,
      if_pos (And.intro (Int.natCast_nonneg _) lt),if_pos (show i-(x.length+1)<w by omega),overlay]
    rfl
  · have at_end : ¬(0≤(i:ℤ) ∧ (i:ℤ)<((x.length+1+w:ℕ):ℤ)) := by omega
    simp only [tail,Int.natCast_zero,if_neg at_end,if_neg (show ¬i-(x.length+1)<w by omega),Option.getD_none]
    split <;> rfl

/-- A finite machine appends s(n) copies of a chosen bit after the existing
input delimiter and returns to the origin. Its cell decoding is independent
of the value of n. -/
theorem prepares (s : Polynomial ℕ) (b : Bool) : Prepares (fun x=>List.replicate (s.eval x.length) b) := by
  let endpoint : Polynomial ℕ:=Polynomial.X+1+s
  obtain ⟨C,clock,locate⟩:=UnaryClock.polynomial_deadline endpoint
  let g:=fun _ : Mark=>b
  let P:=Padding.table C g
  let states:=Fintype.equivFin (Padding.Mode C.extraStates)
  let alphabet:=Fintype.equivFin (Padding.Cell C.workSymbols)
  let E:=P.machine states alphabet
  let display : Symbol E.workSymbols→Mark:=fun a=>let c:=readSymbol P alphabet a; overlay c.raw c.out
  refine ⟨E,display,clock+endpoint+2,rfl,?_⟩
  intro x
  let n:=x.length+1+s.eval x.length
  obtain ⟨t,within,v,stopped,position⟩:=locate x
  obtain ⟨u,hu,same,before⟩:=first_halt C (C.initial x []) t stopped
  let c:=C.run (C.initial x []) t
  have start:=simulation C g x u before
  rw [same] at start
  have ready : lifted C (layout x []) c=⟨(n:ℤ),.inl .finish,mem c.tape (layout x []) (fun _=>.blank)⟩ := by
    change c.control=.halt v at stopped
    have pos : c.pos=(n:ℤ) := by simpa [c,endpoint,n] using position
    simp [lifted,stopped,pos,phase]
  let time:=(1+u)+(n+1)
  have final : P.run (P.initial x) time=
      ⟨0,.inr true,mem c.tape (layout x []) (tail g (layout x []) n 0)⟩ := by
    rw [show time=(1+u)+(n+1) from rfl,Table.run_add,start,ready]
    exact Padding.sweep C g c.tape (layout x []) n
  have view:=P.view_run states alphabet (E.initial x []) time
  rw [P.view_initial] at view
  refine ⟨time,?_,P.machine_halts states alphabet x time true (congrArg Frame.ctrl final),
    (P.machine_pos states alphabet x time).trans (congrArg Frame.pos final),?_⟩
  · simp [time,n,endpoint]; omega
  · funext j
    exact (congrArg (fun f=>let y:=Frame.tape f j; overlay y.raw y.out) (view.trans final)).trans
      (overlay_layout x (s.eval x.length) b j)

/-- On the first halt of the preparer, the existing composition table
enters the verifier on the decoded paired layout, in its ordinary start
state. The verifier can revisit any prepared square or untouched square. -/
theorem pair_runs (E M : Machine) (display : Symbol E.workSymbols→Mark) (x w : Word)
    (u v : ℕ) (a b : Bool) (endE : (E.run (E.initial x []) u).control=.halt a)
    (pos : (E.run (E.initial x []) u).pos=0)
    (tape : display ∘ (E.run (E.initial x []) u).tape=layout x w)
    (endM : (M.run (M.initial x w) v).control=.halt b) :
    ∃t≤u+v,((compose E M display).run ((compose E M display).initial x []) t).control=.halt b := by
  obtain ⟨k,hk,e,early⟩:=first_halt E (E.initial x []) u endE
  have start:=front_run E M display x k early
  rw [e] at start
  have ready : Linked (E:=E) (D:=M) display (front (E.run (E.initial x []) u)) (M.initial x w) := by
    refine Linked.mk pos ?_ (congrArg (fun f : ℤ→Mark=>Sum.inl ∘ f) tape)
    change firstCode (D:=M) ((E.run (E.initial x []) u).control)=Sum.inl (Sum.inr 0)
    rw [endE]; rfl
  have done:=Linked.control (linked_run E M display ready v)
  refine ⟨k+v,Nat.add_le_add_right hk _,(table E M display).machine_halts _ _ x _ b ?_⟩
  rw [Table.run_add,start]
  exact done.trans (congrArg secondCode endM)

/-- Both clocks are evaluated on the same public length. -/
theorem paired_pullback (certificate : Word→Word) (prep : Prepares certificate) (M : Machine)
    (q : Polynomial ℕ) (answer : Language)
    (verify : ∀x,(M.run (M.initial x (certificate x)) (q.eval x.length)).control=.halt (answer x)) :
    InP answer := by
  obtain ⟨E,display,p,_,write⟩:=prep
  refine ⟨compose E M display,p+q,?_⟩
  intro x
  obtain ⟨u,hu,stop,pos,tape⟩:=write x
  obtain ⟨v,hv,done⟩:=pair_runs E M display x (certificate x) u (q.eval x.length) true (answer x)
    stop pos tape (verify x)
  exact (compose E M display).halt_persists _ (by simpa using hv.trans (Nat.add_le_add_right hu _)) done

end PhysicalPnp.HistoryBoundaryNative
