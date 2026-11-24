import PhysicalPnp.VerifierMaskSlotWriter

/-! A finite Mealy writer on the original native tape. It replaces each
public bit by the emitted bit while sweeping right, then returns to zero.
It admits arbitrary finite control independent of the raw input length. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.Mealy

open ConeLoader
open private memory replace from PhysicalPnp.VerifierMaskSlotWriter
open private readSymbol from PhysicalPnp.ConeLoaderTable

structure Code (Q : Type) where
  first : Q
  step : Q→Bool→Q
  emit : Q→Bool→Bool

def transform (C : Code Q) : Q→Word→Word
  | _,[]=>[]
  | q,b::x=>C.emit q b::transform C (C.step q b) x

def output (C : Code Q) := transform C C.first

inductive Mode (Q : Type) | boot | read (q : Q) | home deriving Fintype

private def table (C : Code Q) : Table (Mode Q) (Bool×Mark) where
  start:=.boot
  input b:=(false,b)
  act
    | .boot,c=>⟨.stay,.inl (.read C.first),(true,c.2)⟩
    | .read q,c=>match c.2 with
      | .bit b=>⟨.right,.inl (.read (C.step q b)),(c.1,.bit (C.emit q b))⟩
      | _=>⟨.stay,.inl .home,c⟩
    | .home,c=>if c.1 then ⟨.stay,.inr true,c⟩ else ⟨.left,.inl .home,c⟩

private def live (i : ℕ) (s : Mode Q) (x : Word) : Frame (Mode Q) (Bool×Mark) :=
  ⟨i,.inl s,memory x⟩

private theorem forward (C : Code Q) (q : Q) (pre rest : Word) :
    (table C).run (live pre.length (.read q) (pre++rest)) (rest.length+1)=
      live (pre.length+rest.length) .home (pre++transform C q rest) := by
  induction rest generalizing q pre with
  | nil=>
    have edge : layout pre [] (pre.length:ℤ)=.delimiter := by simp [layout,List.getElem?_append_right]
    simp [Table.run,Table.step,table,live,memory,transform,edge,Direction.offset,Function.update_eq_self]
  | cons b rest ih=>
    let v:=C.emit q b
    have src : layout (pre++b::rest) [] (pre.length:ℤ)=.bit b := by
      simpa using HistoryBoundaryNative.input_mark (pre++b::rest) [] ⟨pre.length,by simp⟩
    have tick : (table C).step (live pre.length (.read q) (pre++b::rest))=
        live (pre++[v]).length (.read (C.step q b)) ((pre++[v])++rest) := by
      simp only [Table.step,live,table,memory,src,Direction.offset,List.length_append,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.cast_add,Nat.cast_one,List.append_assoc,List.singleton_append]
      exact congrArg (Frame.mk _ _) (by simpa [v] using replace pre rest b v)
    rw [show (b::rest).length+1=1+(rest.length+1) by simp; omega,Table.run_add]
    change (table C).run ((table C).step (live pre.length (.read q) (pre++b::rest))) _=_
    rw [tick]
    simpa [transform,v,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (C.step q b) (pre++[v])

private theorem home (C : Code Q) (x : Word) (k : ℕ) :
    (table C).run (live k .home x) (k+1)=⟨0,.inr true,memory x⟩ := by
  induction k with
  | zero=>simp [Table.run,Table.step,table,live,memory,Direction.offset,Function.update_eq_self]
  | succ k ih=>
    have moved : (table C).step (live (k+1) .home x)=live k .home x := by
      simp [Table.step,live,table,memory,show (k:ℤ)+1≠0 by omega,Direction.offset,Function.update_eq_self]
    rw [show k+1+1=1+(k+1) by omega,Table.run_add]
    change (table C).run ((table C).step (live (k+1) .home x)) _=_
    rwa [moved]

def machineWith (C : Code Q) (qs : Mode Q ≃ Fin q) (chars : (Bool×Mark) ≃ Fin a) : Machine :=
  (table C).machine qs chars

def displayWith (C : Code Q) (qs : Mode Q ≃ Fin q) (chars : (Bool×Mark) ≃ Fin a) :
    Symbol (machineWith C qs chars).workSymbols→Mark := Prod.snd ∘ readSymbol (table C) chars

theorem nativeWith (C : Code Q) (qs : Mode Q ≃ Fin q) (as_ : (Bool×Mark) ≃ Fin a) (x : Word) :
    let M:=machineWith C qs as_
    let z:=M.run (M.initial x []) (2*x.length+3)
    z.control=.halt true ∧ MachineReduction.Fresh M (displayWith C qs as_) (output C x) z := by
  let T:=table C
  have boot : T.step (T.initial x)=live 0 (.read C.first) x := by
    simp only [T,Table.step,Table.initial,table,live,memory,Function.comp_apply,Nat.cast_zero,Direction.offset,zero_add]
    congr 1
    funext j
    by_cases e : j=0 <;> simp [Function.update_apply,memory,Function.comp_def,e]
  have go : T.run (live 0 (.read C.first) x) (x.length+1)=live x.length .home (output C x) := by
    simpa [T,output] using forward C C.first [] x
  have finish : T.run (T.initial x) (2*x.length+3)=⟨0,.inr true,memory (output C x)⟩ := by
    rw [show 2*x.length+3=(1+(x.length+1))+(x.length+1) by omega,T.run_add _ (1+(x.length+1)),T.run_add _ 1]
    change T.run (T.run (T.step (T.initial x)) _) _=_
    rw [boot,go]
    exact home C _ _
  have view:=T.view_run qs as_ ((T.machine qs as_).initial x []) (2*x.length+3)
  rw [T.view_initial,finish] at view
  exact ⟨T.machine_halts qs as_ x _ _ (congrArg Frame.ctrl finish),
    (T.machine_pos qs as_ x _).trans (congrArg Frame.pos finish),
    funext (fun j=>congrArg (fun c=>(Frame.tape c j).2) view)⟩

noncomputable def machine [Fintype Q] (C : Code Q) : Machine :=
  machineWith C (Fintype.equivFin _) (Fintype.equivFin _)

noncomputable def display [Fintype Q] (C : Code Q) : Symbol (machine C).workSymbols→Mark :=
  displayWith C (Fintype.equivFin _) (Fintype.equivFin _)

theorem native [Fintype Q] (C : Code Q) (x : Word) :
    let M:=machine C
    let z:=M.run (M.initial x []) (2*x.length+3)
    z.control=.halt true ∧ MachineReduction.Fresh M (display C) (output C x) z :=
  nativeWith C _ _ x

theorem writes [Fintype Q] (C : Code Q) : MachineReduction.Writes (output C) :=
  ⟨machine C,display C,2*Polynomial.X+3,rfl,fun x=>⟨2*x.length+3,by simp,true,native C x⟩⟩

end PhysicalPnp.VerifierMaskHornRecovery.Mealy
