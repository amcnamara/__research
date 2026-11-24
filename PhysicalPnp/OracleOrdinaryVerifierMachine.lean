import PhysicalPnp.OracleOrdinaryVerifierTape
import PhysicalPnp.OraclePhysical

/-! A single tape table checks the unary public word, copies the
certificate bits to positions starting at zero, and hands precisely
the decoded ordinary fresh tape to the given membership machine. -/
namespace PhysicalPnp.OracleOrdinaryVerifier
open ConeLoader Tape

inductive Cell (a : ℕ)
  | raw (m : Mark) | copied (b : Bool) | pending | used | work (s : Symbol a)
  deriving DecidableEq,Fintype

inductive Mode (q : ℕ)
  | select | sep | digit | returnBit (b : Bool) | excess | home | simulate (state : Fin (q+1))
  deriving DecidableEq,Fintype

def decode : Cell a→Symbol a
  | .raw m=>.inl m
  | .copied b=>.inl (.bit b)
  | .work a=>a
  | _=>.inl .blank

def control : Control q → Mode q ⊕ Bool
  | .live q=>.inl (.simulate q)
  | .halt b=>.inr b

def table (D : Machine) : Table (Mode D.extraStates) (Cell D.workSymbols) where
  start:=.select
  input:=Cell.raw
  act
    | .select,.raw (.bit false)=>⟨.right,.inl .sep,.pending⟩
    | .select,.raw .delimiter=>⟨.right,.inl .excess,.raw .delimiter⟩
    | .select,c=>⟨.stay,.inr false,c⟩
    | .sep,.raw .delimiter=>⟨.right,.inl .digit,.raw .delimiter⟩
    | .sep,c=>⟨.right,.inl .sep,c⟩
    | .digit,.used=>⟨.right,.inl .digit,.used⟩
    | .digit,.raw (.bit b)=>⟨.left,.inl (.returnBit b),.used⟩
    | .digit,c=>⟨.stay,.inr false,c⟩
    | .returnBit b,.pending=>⟨.right,.inl .select,.copied b⟩
    | .returnBit b,c=>⟨.left,.inl (.returnBit b),c⟩
    | .excess,.used=>⟨.right,.inl .excess,.used⟩
    | .excess,.raw .blank=>⟨.left,.inl .home,.raw .blank⟩
    | .excess,c=>⟨.stay,.inr false,c⟩
    | .home,.raw .blank=>⟨.right,.inl (.simulate 0),.raw .blank⟩
    | .home,c=>⟨.left,.inl .home,c⟩
    | .simulate q,c=>
      let a:=D.transition q (decode c)
      ⟨a.move,control a.control,.work a.write⟩

def rawBits (a : ℕ) (w : Word) : List (Cell a) := w.map (fun b=>.raw (.bit b))

def used (a j : ℕ) := List.replicate j (Cell.used (a:=a))

abbrev F (D : Machine) := front (Cell.raw (a:=D.workSymbols) .blank) (Q:=Mode D.extraStates)
abbrev B (D : Machine) := back (Cell.raw (a:=D.workSymbols) .blank) (Q:=Mode D.extraStates)

def stage (D : Machine) (done xs ws : Word) :=
  F D done.length (done.map Cell.copied)
    (rawBits _ xs++(.raw .delimiter :: (used _ done.length ++ rawBits _ ws))) .select

theorem initial_stage (D : Machine) (x w : Word) : (table D).initialPair x w=stage D [] x w := by
  have index (ms : List Mark) (i : ℕ) :
      Cell.raw (a:=D.workSymbols) (ms[i]?.getD .blank)=(ms.map Cell.raw)[i]?.getD (.raw .blank) := by
    rw [List.getElem?_map]
    cases ms[i]? <;> rfl
  change Frame.mk 0 _ _=Frame.mk 0 _ _
  congr 1
  funext j
  cases j with
  | negSucc k=>simp [Table.initialPair,table,layout,stage,Tape.front,Tape.memory,Tape.cell]
  | ofNat k=>
    simp only [Table.initialPair,Function.comp_apply,table,layout,Int.ofNat_eq_natCast,Int.natCast_nonneg,
      not_false_eq_true,not_lt_of_ge,if_false,Int.toNat_natCast,stage,Tape.front,Tape.memory,Tape.cell,sub_zero,
      List.length_nil,Nat.cast_zero,List.map_nil,used,List.replicate_zero,List.nil_append]
    rw [index]
    apply congrArg (fun l : List (Cell D.workSymbols)=>l[k]?.getD (.raw .blank))
    simp [rawBits,List.append_assoc,Function.comp_def]

structure Linked (D : Machine) (c : Frame (Mode D.extraStates) (Cell D.workSymbols)) (d : D.Config) : Prop where
  pos : c.pos=d.pos
  code : c.ctrl=control d.control
  tape : decode ∘ c.tape=d.tape

private theorem linked_step (D : Machine) (c : Frame (Mode D.extraStates) (Cell D.workSymbols)) (d : D.Config)
    (h : Linked D c d) : Linked D ((table D).step c) (D.step d) := by
  rcases c with ⟨r,v,t⟩
  rcases d with ⟨p,q,m⟩
  obtain ⟨hp,hc,ht⟩:=h
  change r=p at hp
  change v=control q at hc
  change decode ∘ t=m at ht
  subst r; subst v; subst m
  cases q with
  | halt b=>
    rw [MachineReduction.halted_step D _ (b:=b) rfl]
    exact ⟨rfl,rfl,rfl⟩
  | live i=>
    refine ⟨rfl,rfl,?_⟩
    funext j
    by_cases eq : j=p
    · subst j; simp [Table.step,table,control,Machine.step,Machine.action,decode]
    · simp [Table.step,table,control,Machine.step,Machine.action,Function.update_of_ne eq]

theorem linked_run (D : Machine) {c d} (h : Linked D c d) (t : ℕ) :
    Linked D ((table D).run c t) (D.run d t) := by
  induction t with
  | zero=>exact h
  | succ t ih=>exact linked_step D _ _ ih

private theorem append_blanks (v : A) (xs : List A) (k n : ℕ) :
    (xs++List.replicate n v)[k]?.getD v=xs[k]?.getD v := by
  by_cases small : k<xs.length
  · rw [List.getElem?_append_left small]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt small),List.getElem?_eq_none (Nat.le_of_not_gt small)]
    simp only [List.getElem?_replicate,Option.getD_none]
    split <;> rfl

theorem ready (D : Machine) (w : Word) (j : ℕ) :
    Linked D (F D 0 [.raw .blank]
      (w.map Cell.copied++(.raw .delimiter :: (used _ j++[.raw .blank]))) (.simulate 0)) (D.initial w []) := by
  refine ⟨rfl,rfl,?_⟩
  funext z
  cases z with
  | negSucc k=>
    change decode (cell (.raw .blank) [.raw .blank] (w.map Cell.copied++(.raw .delimiter :: (used D.workSymbols j++[.raw .blank]))) (Int.negSucc k-0))=Sum.inl (layout w [] (Int.negSucc k))
    rw [sub_zero,layout,if_pos (Int.negSucc_lt_zero k)]
    cases k <;> rfl
  | ofNat k=>
    let input:=w.map (fun b=>(Sum.inl (Mark.bit b) : Symbol D.workSymbols))++[.inl .delimiter]
    have all (xs : List (Cell D.workSymbols)) :
        decode (xs[k]?.getD (.raw .blank))=(xs.map decode)[k]?.getD (.inl .blank) := by
      rw [List.getElem?_map]; cases xs[k]? <;> rfl
    have bare (xs : List Mark) :
        ((.inl (xs[k]?.getD .blank)) : Symbol D.workSymbols)=(xs.map Sum.inl)[k]?.getD (.inl .blank) := by
      rw [List.getElem?_map]; cases xs[k]? <;> rfl
    simp only [Function.comp_apply,front,memory,sub_zero,cell,Machine.initial,layout,Int.ofNat_eq_natCast,
      Int.natCast_nonneg,not_lt_of_ge,if_false,Int.toNat_natCast,List.map_nil,List.append_nil,all,bare]
    have clean:=append_blanks (Sum.inl Mark.blank : Symbol D.workSymbols) input k (j+1)
    simpa [input,used,List.replicate_succ',List.append_assoc,Function.comp_def,decode] using clean

end PhysicalPnp.OracleOrdinaryVerifier
