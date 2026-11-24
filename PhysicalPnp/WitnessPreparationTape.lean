import PhysicalPnp.HistoryBoundaryPreparation

/-! Turn an arbitrary native word writer into a preparer that keeps the input.
One track follows the writer, one displays the public input and its growing
certificate. A pair of flags marks the origin and the already copied cells. -/
namespace PhysicalPnp.WitnessPreparation

open ConeLoader
open HistoryBoundaryNative (input_mark past_input)
open private first_halt from PhysicalPnp.MachineReduction
open private at_delimiter from PhysicalPnp.HistoryBoundaryPreparation

inductive Mode (q : ℕ) where
  | boot | simulate (i : Fin (q+1)) | scan | carry (b : Bool) | rewind | finish
  deriving Fintype

structure Cell (a : ℕ) where
  work : Symbol a
  visible : Mark
  origin : Bool
  copied : Bool
  deriving Fintype

private def phase : Control q → Mode q
  | .live i => .simulate i
  | .halt _ => .scan

def table (E : Machine) (out : Symbol E.workSymbols → Mark) : Table (Mode E.extraStates) (Cell E.workSymbols) where
  start := .boot
  input m := ⟨.inl m,m,false,false⟩
  act
    | .boot,c => ⟨.stay,.inl (.simulate 0),{c with origin:=true}⟩
    | .simulate i,c =>
      let a := E.transition i c.work
      ⟨a.move,.inl (phase a.control),{c with work:=a.write}⟩
    | .scan,c => if c.copied then ⟨.right,.inl .scan,c⟩ else
        match out c.work with
        | .bit b => ⟨.right,.inl (.carry b),{c with copied:=true}⟩
        | _ => ⟨.stay,.inl .finish,c⟩
    | .carry b,c => if c.visible=.blank then ⟨.left,.inl .rewind,{c with visible:=.bit b}⟩
        else ⟨.right,.inl (.carry b),c⟩
    | .rewind,c => if c.origin then ⟨.stay,.inl .scan,c⟩ else ⟨.left,.inl .rewind,c⟩
    | .finish,c => if c.origin then ⟨.stay,.inr true,c⟩ else ⟨.left,.inl .finish,c⟩

def mem (work : ℤ → Symbol a) (visible : ℤ → Mark) (k : ℕ) (j : ℤ) : Cell a :=
  ⟨work j,visible j,decide (j=0),decide (0≤j ∧ j<k)⟩

private def lifted (E : Machine) (x : Word) (c : E.Config) : Frame (Mode E.extraStates) (Cell E.workSymbols) :=
  ⟨c.pos,.inl (phase c.control),mem c.tape (layout x []) 0⟩

private theorem boot (E : Machine) (out : Symbol E.workSymbols → Mark) (x : Word) :
    (table E out).step ((table E out).initial x) = lifted E x (E.initial x []) := by
  simp only [Table.step,Table.initial,table,lifted,Machine.initial,phase,Direction.offset,zero_add]
  congr 1
  funext j
  by_cases h : j=0 <;> simp [Function.update_apply,Function.comp_def,mem,h]

private theorem simulate (E : Machine) (out : Symbol E.workSymbols → Mark) (x : Word) (c : E.Config)
    {i} (live : c.control=.live i) :
    (table E out).step (lifted E x c) = lifted E x (E.step c) := by
  cases c with | mk p q w =>
    change q=.live i at live
    subst q
    simp only [Table.step,lifted,phase,table,mem,Machine.step,Machine.action]
    congr 1
    funext j
    by_cases h : j=p <;> simp [mem,Function.update_apply,h]

/-- The writer can use either side of its tape and may halt with either verdict. -/
theorem enter (E : Machine) (out : Symbol E.workSymbols → Mark) (x y : Word) (t : ℕ) (v : Bool)
    (halt : (E.run (E.initial x []) t).control=.halt v)
    (fresh : MachineReduction.Fresh E out y (E.run (E.initial x []) t)) :
    ∃u≤t, (table E out).run ((table E out).initial x) (1+u) =
      ⟨0,.inl .scan,mem (E.run (E.initial x []) t).tape (layout x []) 0⟩ := by
  obtain ⟨u,cheap,same,before⟩ := first_halt E (E.initial x []) t halt
  refine ⟨u,cheap,?_⟩
  have simulateTo (k : ℕ) (early : ∀j<k,∃i,(E.run (E.initial x []) j).control=.live i) :
      (table E out).run ((table E out).initial x) (1+k)=lifted E x (E.run (E.initial x []) k) := by
    induction k with
    | zero => exact boot E out x
    | succ k ih =>
      obtain ⟨i,live⟩ := early k (by omega)
      change (table E out).step ((table E out).run _ (1+k))=_
      rw [ih (fun j lt=>early j (by omega)),simulate E out x _ live]; rfl
  rw [simulateTo u before,same]
  simp only [lifted,fresh.1,halt,phase]

/-- Every field through the last certificate bit is occupied, including the delimiter. -/
theorem occupied (x w : Word) (j : ℕ) (inside : j < x.length+1+w.length) : layout x w j ≠ .blank := by
  by_cases h : j<x.length
  · rw [input_mark x w ⟨j,h⟩]; simp
  by_cases e : j=x.length
  · subst j; rw [at_delimiter]; simp
  rw [past_input x w j (by omega)]
  have index : j-(x.length+1)<(w.map Mark.bit).length := by simp; omega
  simp [List.getElem?_eq_getElem index]

theorem first_blank (x w : Word) : layout x w ((x.length+1+w.length : ℕ) : ℤ) = .blank := by
  rw [past_input x w _ (by omega)]
  simp

theorem append_bit (x w : Word) (b : Bool) :
    Function.update (layout x w) ((x.length+1+w.length : ℕ) : ℤ) (.bit b) = layout x (w++[b]) := by
  funext j
  by_cases neg : j<0
  · have other : j≠((x.length+1+w.length:ℕ):ℤ) := by omega
    simp [layout,Function.update_of_ne other,neg]
  lift j to ℕ using le_of_not_gt neg
  by_cases h : j<x.length
  · have other : (j:ℤ)≠((x.length+1+w.length:ℕ):ℤ) := by omega
    rw [Function.update_of_ne other,input_mark x w ⟨j,h⟩,input_mark x _ ⟨j,h⟩]
  by_cases atEnd : j=x.length
  · subst j
    rw [Function.update_of_ne (show (x.length:ℤ)≠((x.length+1+w.length:ℕ):ℤ) by omega),at_delimiter,at_delimiter]
  have past : x.length<j := by omega
  by_cases e : j=x.length+1+w.length
  · subst j
    rw [Function.update_self,past_input x _ _ past]
    simp
  rw [Function.update_of_ne (show (j:ℤ)≠((x.length+1+w.length:ℕ):ℤ) by omega),past_input x _ j past,past_input x _ j past]
  by_cases old : j-(x.length+1)<w.length
  · simp [List.getElem?_append_left,old]
  · have long : w.length+1≤j-(x.length+1) := by omega
    simp [List.getElem?_eq_none,show w.length≤j-(x.length+1) by omega,long]

end PhysicalPnp.WitnessPreparation
