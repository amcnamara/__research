import PhysicalPnp.RingTapeTriplesReplay

/-! Replay of whole well-formed clauses, including empty clauses, keeps an
exact census of visited stage and occurrence names. -/
namespace PhysicalPnp.RingTapeTriples.Native

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open RingTape HistoryWriter.Stream

def extentRow (p : Pass) (h : ℕ) (c : CNF.Clause (Fin n)) :=
  c.foldl (fun j l=>advanceExtent p j l.1.val) h

def extentForm (p : Pass) (h : ℕ) (F : Formula n) := F.foldl (extentRow p) h

def rowInput (c : CNF.Clause (Fin n)) : Word := true::(c.flatMap literalBytes++[false])
def count (F : Formula n) := (F.map List.length).sum

theorem body_value (p : Pass) (L : ℕ) (c : CNF.Clause (Fin n))
    (h a o x : ℕ) (out : Word) (names : n≤L) (stages : a+c.length≤L) (uses : o+c.length≤L) :
    ∃y,runBits p L (c.flatMap literalBytes) .row (store x h a o out)=
      (.row,store y (extentRow p h c) (a+c.length) (o+c.length)
        (out++(bodyRows p a o c).flatMap rowBytes)) := by
  induction c generalizing h a o x out with
  | nil => exact ⟨x,by simp [runBits,extentRow,bodyRows]⟩
  | cons l cs ih =>
    simp only [List.length_cons] at stages uses
    rw [List.flatMap_cons,runBits_append,literal_value p L x h a o out l (by have := l.1.isLt;omega)
      (by omega) (by omega)]
    obtain ⟨y,rec⟩ := ih (advanceExtent p h l.1.val) (a+1) (o+1) (afterName p l.1.val)
      (out++(foundRows p a o l).flatMap rowBytes) (by omega) (by omega)
    refine ⟨y,rec.trans ?_⟩
    simp [extentRow,bodyRows,List.flatMap_append,Nat.add_assoc,Nat.add_comm 1,List.append_assoc]

theorem clause_value (p : Pass) (L : ℕ) (c : CNF.Clause (Fin n))
    (h a o x : ℕ) (out : Word) (names : n≤L) (stages : a+c.length≤L) (uses : o+c.length≤L) :
    ∃y,runBits p L (rowInput c) .top (store x h a o out)=
      (.top,store y (extentRow p h c) (a+c.length+1) (o+c.length)
        (out++(chunk p a o c).flatMap rowBytes)) := by
  rw [rowInput,runBits,dispatch,begin_value p L x h a o out (by omega),runBits_append]
  obtain ⟨y,rec⟩ := body_value p L c h a o x (out++(beginRows p a).flatMap rowBytes) names stages uses
  rw [rec]
  refine ⟨y,?_⟩
  simp only [runBits,dispatch,end_value p L y _ _ _ _ stages,chunk,List.flatMap_append,List.append_assoc]

theorem section_value (p : Pass) (L : ℕ) (F : Formula n)
    (h a o x : ℕ) (out : Word) (names : n≤L)
    (stages : a+count F+F.length≤L) (uses : o+count F≤L) :
    ∃y,runBits p L (F.flatMap rowInput) .top (store x h a o out)=
      (.top,store y (extentForm p h F) (a+count F+F.length) (o+count F)
        (out++(sections p a o F).flatMap rowBytes)) := by
  induction F generalizing h a o x out with
  | nil => exact ⟨x,by simp [count,sections,runBits,extentForm]⟩
  | cons c F ih =>
    have eq_ : count (c::F)=c.length+count F := rfl
    simp only [eq_,List.length_cons] at stages uses
    obtain ⟨y,rec⟩ := clause_value p L c h a o x out names (by omega) (by omega)
    rw [List.flatMap_cons,runBits_append,rec]
    obtain ⟨z,tail⟩ := ih (extentRow p h c) (a+c.length+1) (o+c.length) y
      (out++(chunk p a o c).flatMap rowBytes) (by omega) (by omega)
    refine ⟨z,tail.trans ?_⟩
    simp only [sections,List.flatMap_append,List.append_assoc,eq_,extentForm,
      List.foldl_cons,List.length_cons]
    congr 2 <;> omega

theorem render_input (F : Formula n) : RingTapeSource.render F=F.flatMap rowInput++[false] := rfl

theorem count_length (F : Formula n) : count F+F.length≤(RingTapeSource.render F).length := by
  have body (c : CNF.Clause (Fin n)) : c.length≤(c.flatMap literalBytes).length := by
    induction c with
    | nil => rfl
    | cons l c ih => simp [literalBytes] at ⊢;omega
  have all_ : count F+F.length≤(F.flatMap rowInput).length := by
    induction F with
    | nil => rfl
    | cons c F ih =>
      have e : count (c::F)=c.length+count F := rfl
      rw [e,List.length_cons,List.flatMap_cons,List.length_append]
      have h := body c
      have rowFit : c.length+1≤(rowInput c).length := by
        simp only [rowInput,List.length_cons,List.length_append,List.length_singleton];omega
      omega
  rw [render_input,List.length_append];omega

theorem pass_value (p : Pass) (F : Formula n) (b : Bank Reg)
    (names : n≤(RingTapeSource.render F).length) :
    ∃x,observe ((runPass p).run (RingTapeSource.render F) b)=
      store x (extentForm p 0 F) (count F+F.length) (count F)
        (b.out++(sections p 0 0 F).flatMap rowBytes) := by
  change ∃x,observe ((scanner p).run _ (zeros.run _ b))=_
  rw [scanner_value,reset_value]
  let L:=(RingTapeSource.render F).length
  have amount := count_length F
  obtain ⟨x,h⟩:=section_value p L F 0 0 0 0 b.out names (by omega) (by omega)
  refine ⟨x,?_⟩
  change (runBits p L (RingTapeSource.render F) .top (store 0 0 0 0 b.out)).2=_
  rw [render_input,runBits_append,h]
  simp [runBits,dispatch,ops,perform]

end PhysicalPnp.RingTapeTriples.Native
