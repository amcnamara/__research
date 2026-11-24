import PhysicalPnp.VerifierMaskMultiplicity
import PhysicalPnp.HistoryBoundaryPreparation

/-! A single ordinary tape pass writes the syntactically available private
sites, then returns home. No formula, parse tree, or length is supplied as advice. -/
namespace PhysicalPnp.VerifierMaskSlots.Writer

open ConeLoader
open VerifierMaskMultiplicity (file mask)

inductive Mode | boot | read (phase : Phase) | home deriving Fintype

private def table : Table Mode (Bool × Mark) where
  start := .boot
  input b := (false,b)
  act
    | .boot,c => ⟨.stay,.inl (.read .top),(true,c.2)⟩
    | .read q,c => match c.2 with
      | .bit b => ⟨.right,.inl (.read (next q b)),(c.1,.bit (decide (q=.sign)))⟩
      | _ => ⟨.stay,.inl .home,c⟩
    | .home,c => if c.1 then ⟨.stay,.inr true,c⟩ else ⟨.left,.inl .home,c⟩

private def memory (x : Word) (j : ℤ) := (decide (j=0),layout x [] j)
private def live (pos : ℕ) (q : Mode) (x : Word) : Frame Mode (Bool×Mark) := ⟨pos,.inl q,memory x⟩

private theorem replace (pre tail : Word) (a b : Bool) :
    Function.update (memory (pre++a::tail)) (pre.length:ℤ) (decide (pre.length=0),.bit b) = memory (pre++b::tail) := by
  funext j
  by_cases neg : j<0
  · have ne : j≠(pre.length:ℤ) := by omega
    simp [Function.update_of_ne ne,memory,layout,neg]
  lift j to ℕ using le_of_not_gt neg
  have spelling (c : Bool) : layout (pre++c::tail) [] j =
      ((pre.map Mark.bit++(.bit c::(tail.map Mark.bit++[.delimiter])))[j]?).getD .blank := by
    simp [layout,List.append_assoc]
  by_cases lo : j<pre.length
  · have ne : (j:ℤ)≠(pre.length:ℤ) := by omega
    have left : j<(pre.map Mark.bit).length := by simpa using lo
    simp only [Function.update_of_ne ne,memory,spelling,List.getElem?_append_left left]
  by_cases eq : j=pre.length
  · subst j; simp [memory,spelling,List.getElem?_append_right]
  have later : (j:ℤ)≠(pre.length:ℤ) := by omega
  have past : (pre.map Mark.bit).length≤j := by simp; omega
  obtain ⟨i,idx⟩ : ∃i, j-(pre.map Mark.bit).length=i+1 := ⟨j-pre.length-1,by simp; omega⟩
  simp only [Function.update_of_ne later,memory,spelling,List.getElem?_append_right past,idx,List.getElem?_cons_succ]

private theorem forward (q : Phase) (pre rest : Word) :
    table.run (live pre.length (.read q) (pre++rest)) (rest.length+1) =
      live (pre.length+rest.length) .home (pre++slots q rest) := by
  induction rest generalizing q pre with
  | nil =>
    have end_ : layout pre [] (pre.length:ℤ)=.delimiter := by simp [layout,List.getElem?_append_right]
    simp [Table.run,Table.step,table,live,memory,slots,end_,Direction.offset,Function.update_eq_self]
  | cons b rest ih =>
    let s := decide (q=.sign)
    have src : layout (pre++b::rest) [] (pre.length:ℤ)=.bit b := by
      have h := HistoryBoundaryNative.input_mark (pre++b::rest) [] ⟨pre.length,by simp⟩
      simpa using h
    have tick : table.step (live pre.length (.read q) (pre++b::rest))=
        live (pre++[s]).length (.read (next q b)) ((pre++[s])++rest) := by
      simp only [Table.step,live,table,memory,src,Direction.offset,List.length_append,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.cast_add,Nat.cast_one,List.append_assoc,List.singleton_append]
      exact congrArg (Frame.mk _ _) (by simpa [s] using replace pre rest b s)
    calc
      _ = table.run (table.step (live pre.length (.read q) (pre++b::rest))) (rest.length+1) := by
        rw [show (b::rest).length+1=1+(rest.length+1) by simp; omega,Table.run_add]; rfl
      _ = _ := by rw [tick]; simpa [slots,s,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (next q b) (pre++[s])

private theorem back (x : Word) (k : ℕ) : table.run (live k .home x) (k+1)=⟨0,.inr true,memory x⟩ := by
  induction k with
  | zero => simp [Table.run,Table.step,live,table,memory,Direction.offset,Function.update_eq_self]
  | succ k ih =>
    have ne : (k:ℤ)+1≠0 := by omega
    have tick : table.step (live (k+1) .home x)=live k .home x := by
      simp [Table.step,live,table,memory,Direction.offset,ne,Function.update_eq_self]
    rw [show k+1+1=1+(k+1) by omega,Table.run_add]
    change table.run (table.step (live (k+1) .home x)) (k+1)=_
    rwa [tick]

open private readSymbol from PhysicalPnp.ConeLoaderTable

/-- The native writer takes exactly 2n+3 transitions, including the final halt. -/
theorem native (x : Word) :
    let A:=Fintype.equivFin (Bool×Mark)
    let Q:=Fintype.equivFin Mode
    let M:=table.machine Q A
    let config:=M.run (M.initial x []) (2*x.length+3)
    config.control=.halt true ∧ MachineReduction.Fresh M (Prod.snd ∘ readSymbol table A) (slots .top x) config := by
  let A:=Fintype.equivFin (Bool×Mark)
  let Q:=Fintype.equivFin Mode
  have boot : table.step (table.initial x)=live 0 (.read .top) x := by
    simp only [Table.step,Table.initial,table,live,memory,Direction.offset,Nat.cast_zero,zero_add]
    congr 1
    funext j
    by_cases e : j=0 <;> simp [memory,Function.update_apply,Function.comp_def,e]
  have go : table.run (live 0 (.read .top) x) (x.length+1)=live x.length .home (slots .top x) := by
    simpa using forward .top [] x
  have end_ : table.run (table.initial x) (2*x.length+3)=⟨0,.inr true,memory (slots .top x)⟩ := by
    rw [show 2*x.length+3=(1+(x.length+1))+(x.length+1) by omega,table.run_add _ (1+(x.length+1)) (x.length+1),table.run_add _ 1 (x.length+1)]
    change table.run (table.run (table.step (table.initial x)) _) _=_
    rw [boot,go,back]
  have view := table.view_run Q A ((table.machine Q A).initial x []) (2*x.length+3)
  rw [table.view_initial,end_] at view
  refine ⟨table.machine_halts Q A x _ _ (congrArg Frame.ctrl end_), (table.machine_pos Q A x _).trans (congrArg Frame.pos end_),?_⟩
  funext j
  exact congrArg (fun c=>(Frame.tape c j).2) view

theorem writes : MachineReduction.Writes (slots .top) := by
  let A:=Fintype.equivFin (Bool×Mark)
  let Q:=Fintype.equivFin Mode
  exact ⟨table.machine Q A,Prod.snd ∘ readSymbol table A,2*Polynomial.X+3,rfl,
    fun x=>⟨2*x.length+3,by simp,true,native x⟩⟩

end PhysicalPnp.VerifierMaskSlots.Writer
