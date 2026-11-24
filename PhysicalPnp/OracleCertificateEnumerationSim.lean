import PhysicalPnp.OracleCertificateEnumerationPrepare
import PhysicalPnp.OracleOrdinaryVerifierTape
import PhysicalPnp.OraclePhysical

/-! Each candidate feeds the same ordinary finite transition table its
actual fresh input and witness tape. Two stacks represent the left and
right halves of that tape, including arbitrary written work symbols. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel
open OracleOrdinaryVerifier.Tape
open private paint_left paint_right from PhysicalPnp.OracleOrdinaryVerifierTape
open private first_halt from PhysicalPnp.MachineReduction

private theorem stay (v a : X) (p : ℤ) (l r : List X) :
    Function.update (memory v p l r) p a = memory v p l (a::r.tail) := by
  funext j
  obtain ⟨z,rfl⟩ : ∃z : ℤ,j=p+z := ⟨j-p,by omega⟩
  cases z with
  | negSucc z =>
    have ne : p+Int.negSucc z ≠ p := by omega
    simp [memory,cell,Function.update_of_ne ne]
  | ofNat z =>
    cases z with
    | zero => rw [show p+Int.ofNat 0=p by simp,Function.update_self,read_head]; rfl
    | succ z =>
      have ne : p+Int.ofNat (z+1) ≠ p := by simp only [Int.ofNat_eq_natCast]; omega
      rw [Function.update_of_ne ne]
      simp only [memory,add_sub_cancel_left,cell]
      cases r <;> rfl

def Linked (D : Machine) (c : D.Config) (l r : List (Symbol D.workSymbols)) :=
  c.tape = memory blank c.pos l r

private theorem head_value (s : List X) (v : X) : s.head?.getD v = s.headD v := by cases s <;> rfl

private theorem one_step (D : Machine) (n : ℕ) (s : Word) (d : D.Config) (i : Fin (D.extraStates+1))
    (live : d.control = .live i) (l r : List (Symbol D.workSymbols)) (link : Linked D d l r) :
    ∃ l' r', Linked D (D.step d) l' r' ∧ l'.length+r'.length ≤ l.length+r.length+2 ∧
      Runs D (.inl (.simulate i)) (bank [] n s [] l r) 2
        (after (D.step d).control) (bank [] n s [] l' r') := by
  obtain ⟨p,q,m⟩ := d
  change q=.live i at live
  change m=memory blank p l r at link
  subst q; subst m
  let op := D.transition i (r.headD blank)
  have physical : D.step ⟨p,.live i,memory blank p l r⟩ =
      ⟨p+op.move.offset,op.control,Function.update (memory blank p l r) p op.write⟩ := by
    simp [Machine.step,Machine.action,op]
  rw [physical]
  cases mv : op.move with
  | stay =>
    refine ⟨l,op.write::r.tail,?_,by simp; omega,?_⟩
    · simpa [Linked,mv,Direction.offset] using stay blank op.write p l r
    apply (Runs.one D _ _ _ _ ?_).mono (by decide)
    simp only [next,graph,bank,top_row,row_right,row_left,head_value,show (D.transition i (r.headD blank)).move=_ from mv,edits,edit_row,keeps,drops,pushes,puts]
    rfl
  | right =>
    refine ⟨op.write::l,r.tail,?_,by simp; omega,?_⟩
    · simpa [Linked,mv,Direction.offset] using paint_right blank op.write p l r
    apply (Runs.one D _ _ _ _ ?_).mono (by decide)
    simp only [next,graph,bank,top_row,row_right,row_left,head_value,show (D.transition i (r.headD blank)).move=_ from mv,edits,edit_row,keeps,drops,pushes,puts]
    rfl
  | left =>
    refine ⟨l.tail,l.headD blank::op.write::r.tail,?_,by simp; omega,?_⟩
    · simpa [Linked,mv,Direction.offset,sub_eq_add_neg] using paint_left blank op.write p l r
    have first : Runs D (.inl (.simulate i)) (bank [] n s [] l r) 1
        (.inl (.west op.control (l.headD blank))) (bank [] n s [] l.tail (op.write::r.tail)) := by
      apply Runs.one
      simp only [next,graph,bank,top_row,row_right,row_left,head_value,show (D.transition i (r.headD blank)).move=_ from mv,edits,edit_row,keeps,drops,pushes,puts]
      rfl
    have second : Runs D (.inl (.west op.control (l.headD blank))) (bank [] n s [] l.tail (op.write::r.tail)) 1
        (after op.control) (bank [] n s [] l.tail (l.headD blank::op.write::r.tail)) := by
      apply Runs.one
      simp [next,graph,bank,edits]
    exact first.join second

private theorem prefix_run (D : Machine) (n : ℕ) (s : Word) (d : D.Config) (l r : List (Symbol D.workSymbols))
    (link : Linked D d l r) (t : ℕ) (alive : ∀u<t,∃i,(D.run d u).control=.live i) :
    ∃ l' r', Linked D (D.run d t) l' r' ∧ l'.length+r'.length ≤ l.length+r.length+2*t ∧
      Runs D (after d.control) (bank [] n s [] l r) (2*t)
        (after (D.run d t).control) (bank [] n s [] l' r') := by
  induction t with
  | zero => exact ⟨l,r,link,by simp,Runs.zero ..⟩
  | succ t ih =>
    obtain ⟨ls,rs,linked,cap,run⟩ := ih (fun u h => alive u (by omega))
    obtain ⟨i,live⟩ := alive t (Nat.lt_succ_self _)
    obtain ⟨ys,zs,ready,size,step⟩ := one_step D n s _ i live ls rs linked
    rw [live] at run
    exact ⟨ys,zs,ready,by omega,(run.join step).mono (by omega)⟩

private theorem first_tape (D : Machine) (n : ℕ) (s : Word) :
    Linked D (D.initial (OraclePhysical.unary n) s) [] (initialTape n s) := by
  unfold Linked
  funext j
  change Sum.inl (layout (OraclePhysical.unary n) s j) = memory blank 0 [] (initialTape n s) j
  cases j with
  | negSucc k => simp [memory,cell,layout,blank]
  | ofNat k =>
    let cells := (OraclePhysical.unary n).map Mark.bit ++ [.delimiter] ++ s.map Mark.bit
    have map : cells.map (Sum.inl : Mark → Symbol D.workSymbols) = initialTape n s := by
      simp [cells,initialTape,OraclePhysical.unary,bit,delim,List.map_map,Function.comp_def,List.append_assoc]
    have view : ((Sum.inl (cells[k]?.getD Mark.blank)) : Symbol D.workSymbols) =
        (cells.map Sum.inl)[k]?.getD blank := by rw [List.getElem?_map]; cases cells[k]? <;> rfl
    simpa [memory,cell,layout,show ¬(k:ℤ)<0 by omega,←map,cells] using view

/-- Use the first actual halt of the original checker. A westward move
takes two stack instructions, and the other directions take one. -/
theorem checker_call (D : Machine) (n : ℕ) (s : Word) (t : ℕ) (v : Bool)
    (accept : (D.run (D.initial (OraclePhysical.unary n) s) t).control=.halt v) :
    ∃l r : List (Symbol D.workSymbols), l.length+r.length ≤ n+s.length+1+2*t ∧
      Runs D (.inl (.simulate 0)) (bank [] n s [] [] (initialTape n s)) (2*t)
        (if v then .inr true else .inl .clean) (bank [] n s [] l r) := by
  obtain ⟨u,cheap,same,early⟩ := first_halt D _ t accept
  obtain ⟨l,r,_,height,path⟩ := prefix_run D n s _ [] _ (first_tape D n s) u early
  rw [same,accept] at path
  refine ⟨l,r,?_,?_⟩
  · simp [initialTape] at height; omega
  · cases v <;> exact path.mono (by omega)

theorem clean (D : Machine) (n : ℕ) (s : Word) (l r : List (Symbol D.workSymbols)) :
    Runs D (.inl .clean) (bank [] n s [] l r) (l.length+r.length+1)
      (.inl .minus) (bank [] n s [] [] []) := by
  match l,r with
  | [],[] => apply Runs.one; simp [next,graph,bank,edits]
  | [],a::r =>
    have first : Runs D (.inl .clean) (bank [] n s [] [] (a::r)) 1 (.inl .clean) (bank [] n s [] [] r) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D n s [] r)).mono (by simp; omega)
  | a::l,[] =>
    have first : Runs D (.inl .clean) (bank [] n s [] (a::l) []) 1 (.inl .clean) (bank [] n s [] l []) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D n s l [])).mono (by simp; omega)
  | a::l,b::r =>
    have first : Runs D (.inl .clean) (bank [] n s [] (a::l) (b::r)) 1 (.inl .clean) (bank [] n s [] l r) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D n s l r)).mono (by simp; omega)
termination_by l.length+r.length

end PhysicalPnp.OracleCertificateEnumeration
