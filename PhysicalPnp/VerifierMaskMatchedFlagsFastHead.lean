import PhysicalPnp.VerifierMaskMatchedFlagsBounds
import PhysicalPnp.FixedSearchCrossing

/-! Stop while reading the sign immediately after the first singleton row.
The reader counts the first literal separately, skips any further literals
in a row, and recognizes the end of a singleton from the public framing. -/
namespace PhysicalPnp.VerifierMaskMatchedFlagsFastHead
open VerifierMaskMatchedFlags (file fileBefore before after)
open private frame from PhysicalPnp.HistoryCNF
open private run_step from PhysicalPnp.FixedSearchCrossing

/-- 0–2 read the row, first literal and its sign. 3–5 skip its name and
test for a second literal. 6–9 skip the remaining literals of a longer
row. 10–12 consume the next row tag, literal tag and answer sign. -/
private def advance (s : Fin 13) (b : Bool) : Control 12 :=
  match s.val with
  | 0 => .live 1
  | 1 => .live 2
  | 2 => .live 3
  | 3 => .live (if b then 4 else 5)
  | 4 => .live 3
  | 5 => .live (if b then 6 else 10)
  | 6 => .live 7
  | 7 => .live (if b then 8 else 9)
  | 8 => .live 7
  | 9 => .live (if b then 6 else 0)
  | 10 => .live 11
  | 11 => .live 12
  | _ => .halt b

def machine : Machine where
  extraStates:=12
  workSymbols:=0
  transition q s:=match s with
    | .inl (.bit b)=>match advance q b with
      | .live u=>⟨.right,.live u,s⟩
      | .halt a=>⟨.stay,.halt a,s⟩
    | _=>⟨.stay,.halt false,s⟩

theorem controls : machine.extraStates+1=13 ∧ machine.workSymbols=0 := ⟨rfl,rfl⟩

private inductive Moves : Fin 13→Word→Fin 13→Prop
  | nil (q) : Moves q [] q
  | cons {q u r b bs} (step : advance q b=.live u) (rest : Moves u bs r) : Moves q (b::bs) r

private theorem Moves.append {q u r words tail} (p : Moves q words u) (h : Moves u tail r) :
    Moves q (words++tail) r := by
  induction p with
  | nil=>exact h
  | cons one _ ih=>exact .cons one (ih h)

private theorem digits (ds : Word) : Moves 3 (BinarySATRaw.digitsCode ds) 5 := by
  induction ds with
  | nil=>exact .cons rfl (.nil _)
  | cons b ds ih=>exact .cons rfl (.cons rfl ih)

private theorem packet : Moves 0 VerifierMaskHornRepeat.packet 0 := by
  repeat first | exact .nil _ | refine .cons rfl ?_

private theorem many (m : ℕ) : Moves 0 (List.replicate m VerifierMaskHornRepeat.packet).flatten 0 := by
  induction m with
  | zero=>exact .nil _
  | succ m ih=>rw [List.replicate_succ,List.flatten_cons]; exact packet.append ih

private theorem prefix_moves (n : ℕ) : Moves 0 (fileBefore n) 12 := by
  apply (many (11+4*n)).append
  have start : Moves 0 [true,true,true] 3 := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  have finish : Moves 5 [false,true,true] 12 := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  have spelled : before n=[true,true,true]++(BinarySATRaw.digitsCode (List.replicate n false)++[false,true,true]) := by
    simp [before,BinarySATRaw.clauseCode,BinarySATRaw.literalCode,frame,List.append_assoc]
  rw [spelled]
  exact start.append ((digits _).append finish)

private def atSite (x : Word) (i : ℕ) (q : Fin 13) : machine.Config :=
  ⟨i,.live q,(machine.initial x []).tape⟩

private theorem reads_bit (pre : Word) (b : Bool) (tail : Word) :
    layout (pre++b::tail) [] (pre.length:ℤ)=.bit b := by
  simpa using HistoryBoundaryNative.input_mark (pre++b::tail) [] ⟨pre.length,by simp⟩

private theorem live_tick (x : Word) (i : ℕ) (q u : Fin 13) (b : Bool)
    (mark : layout x [] (i:ℤ)=.bit b) (next : advance q b=.live u) :
    machine.step (atSite x i q)=atSite x (i+1) u := by
  have tape : (machine.initial x []).tape (i:ℤ)=.inl (.bit b) := congrArg Sum.inl mark
  have action : machine.action (.live q) ((machine.initial x []).tape i)=⟨.right,.live u,.inl (.bit b)⟩ := by
    rw [tape]; simp [Machine.action,machine,next]
  simp only [atSite,Machine.step,action,Direction.offset,Nat.cast_add,Nat.cast_one]
  rw [←tape,Function.update_eq_self]

private theorem travel {q r words} (h : Moves q words r) (pre tail : Word) :
    let x:=pre++(words++tail)
    machine.run (atSite x pre.length q) words.length=atSite x (pre.length+words.length) r := by
  induction h generalizing pre with
  | nil=>simp [Machine.run]
  | @cons q u r b bs step _ ih=>
    change machine.run _ (bs.length+1)=_
    simp only [List.cons_append]
    rw [run_step,live_tick _ pre.length q u b (reads_bit pre b (bs++tail)) step]
    have next:=ih (pre++[b])
    simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using next

theorem poised (n : ℕ) (b : Bool) :
    machine.run (machine.initial (file n b) []) (fileBefore n).length =
      ⟨(fileBefore n).length,.live 12,(machine.initial (file n b) []).tape⟩ := by
  rw [VerifierMaskMatchedFlags.file_split]
  simpa [atSite] using travel (prefix_moves n) [] (b::after n)

def clock (n : ℕ) := 14*(11+4*n)+(7+2*n)+1

theorem native (n : ℕ) (b : Bool) :
    (machine.run (machine.initial (file n b) []) (clock n)).control=.halt b := by
  have mark : layout (file n b) [] ((fileBefore n).length:ℤ)=.bit b := by
    rw [VerifierMaskMatchedFlags.file_split]
    exact reads_bit _ _ _
  rw [clock,←VerifierMaskMatchedFlags.fileBefore_length,Machine.run,poised]
  simp [Machine.step,Machine.action,machine,Machine.initial,mark,advance]
  rfl

theorem first_halt (n : ℕ) (b : Bool) (t : ℕ) (a : Bool) :
    (machine.run (machine.initial (file n b) []) t).control=.halt a ↔ clock n≤t ∧ a=b := by
  constructor
  · intro yes
    refine ⟨?_,machine.halt_unique _ yes (native n b)⟩
    by_contra! before_
    have early : t≤(fileBefore n).length := by rw [VerifierMaskMatchedFlags.fileBefore_length]; unfold clock at before_; omega
    have same:=machine.halt_persists _ early yes
    rw [poised] at same
    contradiction
  · rintro ⟨enough,rfl⟩
    exact machine.halt_persists _ enough (native n _)

theorem optimal (n : ℕ) (M : Machine) (s t : ℕ)
    (no : (M.run (M.initial (file n false) []) s).control=.halt false)
    (yes : (M.run (M.initial (file n true) []) t).control=.halt true) :
    clock n≤min s t := VerifierMaskMatchedFlags.head_lower n M s t no yes

theorem zero (b : Bool) :
    (machine.run (machine.initial (file 0 b) []) 162).control=.halt b := native 0 b

end PhysicalPnp.VerifierMaskMatchedFlagsFastHead
