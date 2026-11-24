import PhysicalPnp.TotalWitnessBitSpaced
import PhysicalPnp.MachineReduction

/-! Tape layout for a polynomial SAT preimage. The first scan preserves the
original certificate cells and exposes an ordinary fresh input to the writer.
The displayed output then overlays the saved bits. -/
namespace PhysicalPnp.TotalWitnessBit.Overlay

open ConeLoader
open private delimiter outside from PhysicalPnp.MachineReduction

/-- Saved physical positions to the right of the writer's output delimiter. -/
def tail (n m : ℕ) (w : Word) := (List.replicate (n+1) false++w).drop (m+1)

def backing (n : ℕ) (w : Word) : ℤ→Mark
  | .negSucc _ => .blank
  | .ofNat j => (((List.replicate (n+1) false++w)[j]?).map Mark.bit).getD .blank

def overlay : Mark→Mark→Mark
  | .blank,s => s
  | m,_ => m

private theorem at_bit (x w : Word) (j : ℕ) (h : j<x.length) : layout x w j=.bit x[j] := by
  have bound : j<(x.map Mark.bit).length := by simpa using h
  simp [layout,List.append_assoc,List.getElem?_append_left bound,List.getElem?_eq_getElem h]

private theorem at_sep (x w : Word) : layout x w x.length=.delimiter := by
  simp [layout,List.append_assoc,List.getElem?_append_right (show (x.map Mark.bit).length≤x.length by simp)]

private theorem past (x w : Word) (j : ℕ) (h : x.length<j) :
    layout x w j=((w[j-(x.length+1)]?).map Mark.bit).getD .blank := by
  have far : (x.map Mark.bit++[Mark.delimiter]).length≤j := by simp; omega
  simp only [layout,if_neg (not_lt.mpr (Int.natCast_nonneg j)),Int.toNat_natCast,
    List.getElem?_append_right far,List.length_append,List.length_map,List.length_singleton,List.getElem?_map]

theorem overlay_eq (y w : Word) (n : ℕ) (j : ℤ) :
    overlay (layout y [] j) (backing n w j)=layout y (tail n y.length w) j := by
  cases j with
  | negSucc j => simp [layout,backing,overlay]
  | ofNat j =>
    change overlay (layout y [] (j:ℤ)) (backing n w (j:ℤ))=layout y (tail n y.length w) (j:ℤ)
    by_cases before : j<y.length
    · rw [at_bit y [] j before,at_bit y _ j before]; rfl
    by_cases eq : j=y.length
    · subst j; simp [at_sep,overlay]
    have far : y.length<j := by omega
    rw [outside y far,past y _ j far]
    simp [backing,overlay,tail,List.getElem?_drop,show y.length+1+(j-(y.length+1))=j by omega]

theorem tailored (n m : ℕ) (mask : Word) :
    tail n m (List.replicate (m+1) false++true::mask) =
      List.replicate (n+1) false++true::mask := by
  unfold tail
  rw [←List.append_assoc,←List.replicate_add,
    List.drop_append_of_le_length (by simp : m+1≤(List.replicate (n+1+(m+1)) false).length)]
  simp

inductive Phase (u v : ℕ)
  | load | back | write (q : Fin (u+1)) | check (q : Fin (v+1))
  deriving Fintype

abbrev Cell (E D : Machine) := Mark × (Symbol E.workSymbols ⊕ Symbol D.workSymbols)

private def incoming (E D : Machine) (m : Mark) : Cell E D := (m,.inl (.inl .blank))

def writerControl {E D : Machine} : Control E.extraStates → Phase E.extraStates D.extraStates ⊕ Bool
  | .live q => .inl (.write q) | .halt _ => .inl (.check 0)

def finalControl {E D : Machine} : Control D.extraStates → Phase E.extraStates D.extraStates ⊕ Bool
  | .live q => .inl (.check q) | .halt b => .inr b

private def writerSymbol {E D : Machine} (c : Cell E D) : Symbol E.workSymbols :=
  c.2.elim id (fun _=>.inl .blank)

def checkSymbol {E D : Machine} (out : Symbol E.workSymbols→Mark) (c : Cell E D) : Symbol D.workSymbols :=
  c.2.elim (fun v=>.inl (overlay (out v) c.1)) id

def table (E D : Machine) (out : Symbol E.workSymbols→Mark) :
    Table (Phase E.extraStates D.extraStates) (Cell E D) where
  start := .load
  input := incoming E D
  act
    | .load,c => match c.1 with
      | .bit b => ⟨.right,.inl .load,(.bit false,.inl (.inl (.bit b)))⟩
      | .delimiter => ⟨.left,.inl .back,(.bit false,.inl (.inl .delimiter))⟩
      | .blank => ⟨.stay,.inr false,c⟩
    | .back,c => match c.1 with
      | .blank => ⟨.right,.inl (.write 0),c⟩
      | _ => ⟨.left,.inl .back,c⟩
    | .write q,c =>
      let a:=E.transition q (writerSymbol c)
      ⟨a.move,writerControl a.control,(c.1,.inl a.write)⟩
    | .check q,c =>
      let a:=D.transition q (checkSymbol out c)
      ⟨a.move,finalControl a.control,(c.1,.inr a.write)⟩

private def loaded (E D : Machine) (x w : Word) (t : ℕ) (j : ℤ) : Cell E D :=
  if 0≤j ∧ j<(t:ℤ) then (.bit false,.inl (.inl (layout x [] j))) else incoming E D (layout x w j)

private theorem load_zero (E D : Machine) (x w : Word) :
    loaded E D x w 0=incoming E D ∘ layout x w := by funext j; simp [loaded]

private theorem load_one (E D : Machine) (x w : Word) (t : ℕ) :
    Function.update (loaded E D x w t) (t:ℤ) (.bit false,.inl (.inl (layout x [] t))) =
      loaded E D x w (t+1) := by
  funext j
  by_cases eq : j=(t:ℤ)
  · subst j; simp [loaded]
  · have span : (0≤j ∧ j<((t+1:ℕ):ℤ)) ↔ (0≤j ∧ j<(t:ℤ)) := by omega
    simp only [Function.update_of_ne eq,loaded,span]

private theorem load_prefix (E D : Machine) (out) (x w : Word) (k : ℕ) (h : k≤x.length) :
    (table E D out).run ((table E D out).initialPair x w) k =
      ⟨k,.inl .load,loaded E D x w k⟩ := by
  induction k with
  | zero => simp [Table.run,Table.initialPair,table,load_zero]
  | succ k ih =>
    rw [Table.run,ih (by omega)]
    have here : (loaded E D x w k k).1=.bit x[k] := by simp [loaded,incoming,at_bit x w k (by omega)]
    have upd:=load_one E D x w k
    rw [at_bit x [] k (by omega)] at upd
    simp only [Table.step,table,here,Direction.offset,Nat.cast_add_one,upd]

private theorem rewind (E D : Machine) (out) (a : ℤ→Cell E D) (p : ℤ) (k : ℕ)
    (covered : ∀ j:ℕ,j<k → (a (p-j)).1=.bit false) :
    (table E D out).run ⟨p,.inl .back,a⟩ k=⟨p-k,.inl .back,a⟩ := by
  induction k with
  | zero => simp [Table.run]
  | succ k ih =>
    rw [Table.run,ih (fun j h=>covered j (by omega))]
    simp [Table.step,table,covered k (by omega),Direction.offset]; omega

def front (E D : Machine) (n : ℕ) (w : Word) (c : E.Config) :
    Frame (Phase E.extraStates D.extraStates) (Cell E D) :=
  ⟨c.pos,writerControl c.control,fun j=>(backing n w j,.inl (c.tape j))⟩

private theorem loaded_all (E D : Machine) (x w : Word) :
    loaded E D x w (x.length+1) = fun j=>(backing x.length w j,Sum.inl ((E.initial x []).tape j)) := by
  funext j
  cases j with
  | negSucc j => simp [loaded,backing,incoming,layout,Machine.initial]
  | ofNat j =>
    by_cases bound : j<x.length+1
    · have small : j<(List.replicate (x.length+1) false).length := by simpa using bound
      simp [loaded,backing,Machine.initial,bound,List.getElem?_append_left small,
        List.getElem?_eq_getElem small,show (j:ℤ)<x.length+1 by omega]
    · have large : (List.replicate (x.length+1) false).length≤j := by simp; omega
      have far : x.length<j := by omega
      simp [loaded,backing,Machine.initial,bound,incoming,past x w j far,outside x far,
        List.getElem?_append_right large,show ¬(j:ℤ)<x.length+1 by omega]

theorem boot (E D : Machine) (out) (x w : Word) :
    (table E D out).run ((table E D out).initialPair x w) (2*x.length+2) =
      front E D x.length w (E.initial x []) := by
  let T:=table E D out
  let a:=loaded E D x w (x.length+1)
  have here : (loaded E D x w x.length x.length).1=.delimiter := by simp [loaded,incoming,at_sep]
  have upd:=load_one E D x w x.length
  rw [at_sep] at upd
  have turn : T.run (T.initialPair x w) (x.length+1)=⟨(x.length:ℤ)-1,.inl .back,a⟩ := by
    rw [Table.run,load_prefix E D out x w _ le_rfl]
    simp [T,Table.step,table,here,Direction.offset,sub_eq_add_neg,upd,a]
  have back:=rewind E D out a ((x.length:ℤ)-1) x.length (fun j hj=>by
    have inside : 0≤(x.length:ℤ)-1-j ∧ (x.length:ℤ)-1-j<((x.length+1:ℕ):ℤ) := by omega
    simp only [a,loaded,if_pos inside])
  have neg : (a (-1)).1=.blank := by simp [a,loaded,incoming,layout]
  change T.run _ _=_
  rw [show 2*x.length+2=(x.length+1+x.length)+1 by omega,Table.run,Table.run_add,turn,back,
    show (x.length:ℤ)-1-x.length= -1 by omega]
  simp only [T,Table.step,table,neg,Direction.offset,neg_add_cancel,Function.update_eq_self]
  rw [show a=fun j=>(backing x.length w j,Sum.inl ((E.initial x []).tape j)) from loaded_all ..]
  rfl

end PhysicalPnp.TotalWitnessBit.Overlay
