import PhysicalPnp.VerifierSparseMaskTape
import PhysicalPnp.OracleCertificateEnumerationSim

/-! The two work stacks simulate each original verifier instruction while
the raw word and mask remain on separate registers. -/
namespace PhysicalPnp.VerifierSparseMask
open OracleCertificateEnumeration (Linked bit delim blank row_right row_left top_row edits edit_row keeps drops pushes puts)
open OracleCertificateEnumeration.Parallel
open OracleOrdinaryVerifier.Tape
open private paint_left paint_right from PhysicalPnp.OracleOrdinaryVerifierTape
open private stay head_value from PhysicalPnp.OracleCertificateEnumerationSim
open private first_halt from PhysicalPnp.MachineReduction

private theorem one_step (D : Machine) (x : Word) (ds : List Digit) (d : D.Config) (i : Fin (D.extraStates+1))
    (live : d.control = .live i) (l r : List (Symbol D.workSymbols)) (link : Linked D d l r) :
    ∃ l' r', Linked D (D.step d) l' r' ∧ l'.length+r'.length ≤ l.length+r.length+2 ∧
      Runs D (.inl (.simulate i)) (bank [] [] x ds l r) 2
        (resume (D.step d).control) (bank [] [] x ds l' r') := by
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
    have first : Runs D (.inl (.simulate i)) (bank [] [] x ds l r) 1
        (.inl (.west op.control (l.headD blank))) (bank [] [] x ds l.tail (op.write::r.tail)) := by
      apply Runs.one
      simp only [next,graph,bank,top_row,row_right,row_left,head_value,show (D.transition i (r.headD blank)).move=_ from mv,edits,edit_row,keeps,drops,pushes,puts]
      rfl
    have second : Runs D (.inl (.west op.control (l.headD blank))) (bank [] [] x ds l.tail (op.write::r.tail)) 1
        (resume op.control) (bank [] [] x ds l.tail (l.headD blank::op.write::r.tail)) := by
      apply Runs.one
      simp [next,graph,bank,edits]
    exact first.join second

private theorem prefix_run (D : Machine) (x : Word) (ds : List Digit) (d : D.Config) (l r : List (Symbol D.workSymbols))
    (link : Linked D d l r) (t : ℕ) (alive : ∀u<t,∃i,(D.run d u).control=.live i) :
    ∃ l' r', Linked D (D.run d t) l' r' ∧ l'.length+r'.length ≤ l.length+r.length+2*t ∧
      Runs D (resume d.control) (bank [] [] x ds l r) (2*t)
        (resume (D.run d t).control) (bank [] [] x ds l' r') := by
  induction t with
  | zero => exact ⟨l,r,link,by simp,Runs.zero ..⟩
  | succ t ih =>
    obtain ⟨ls,rs,linked,cap,run⟩ := ih (fun u h => alive u (by omega))
    obtain ⟨i,live⟩ := alive t (Nat.lt_succ_self _)
    obtain ⟨ys,zs,ready,size,step⟩ := one_step D x ds _ i live ls rs linked
    rw [live] at run
    exact ⟨ys,zs,ready,by omega,(run.join step).mono (by omega)⟩


private theorem freshTape (D : Machine) (x w : Word) : Linked D (D.initial x w) [] (tape x w) := by
  unfold Linked
  funext j
  change Sum.inl (layout x w j) = memory blank 0 [] (tape x w) j
  cases j with
  | negSucc k=>simp [memory,cell,layout,blank]
  | ofNat k=>
    let cells:=x.map Mark.bit++[.delimiter]++w.map Mark.bit
    have map : cells.map (Sum.inl : Mark→Symbol D.workSymbols) = tape x w := by
      simp [cells,tape,bit,delim,List.map_map,Function.comp_def,List.append_assoc]
      rfl
    have view : (Sum.inl (cells[k]?.getD Mark.blank) : Symbol D.workSymbols) =
        (cells.map Sum.inl)[k]?.getD blank := by rw [List.getElem?_map]; cases cells[k]? <;> rfl
    simpa [memory,cell,layout,show ¬(k:ℤ)<0 by omega,←map,cells] using view

theorem call (D : Machine) (x : Word) (ds : List Digit) (t : ℕ) (b : Bool)
    (halt : (D.run (D.initial x (ds.map flag)) t).control=.halt b) :
    ∃l r : List (Symbol D.workSymbols), l.length+r.length≤x.length+ds.length+1+2*t ∧
      Runs D (.inl (.simulate 0)) (bank [] [] x ds [] (tape x (ds.map flag))) (2*t)
        (if b then .inl .report else .inl .clean) (bank [] [] x ds l r) := by
  obtain ⟨j,cheap,same,early⟩:=first_halt D _ t halt
  obtain ⟨l,r,_,height,path⟩:=prefix_run D x ds _ [] _ (freshTape D x _) j early
  rw [same,halt] at path
  refine ⟨l,r,?_,?_⟩
  · simp [tape] at height; omega
  · cases b <;> exact path.mono (by omega)

theorem clean (D : Machine) (x : Word) (ds : List Digit) (l r : List (Symbol D.workSymbols)) :
    Runs D (.inl .clean) (bank [] [] x ds l r) (l.length+r.length+1)
      (.inl (.advance true)) (bank [] [] x ds [] []) := by
  match l,r with
  | [],[] => apply Runs.one; simp [next,graph,bank,edits]
  | [],a::r =>
    have first : Runs D (.inl .clean) (bank [] [] x ds [] (a::r)) 1 (.inl .clean) (bank [] [] x ds [] r) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D x ds [] r)).mono (by simp; omega)
  | a::l,[] =>
    have first : Runs D (.inl .clean) (bank [] [] x ds (a::l) []) 1 (.inl .clean) (bank [] [] x ds l []) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D x ds l [])).mono (by simp; omega)
  | a::l,b::r =>
    have first : Runs D (.inl .clean) (bank [] [] x ds (a::l) (b::r)) 1 (.inl .clean) (bank [] [] x ds l r) := by
      apply Runs.one; simp [next,graph,bank,edits]
    exact (first.join (clean D x ds l r)).mono (by simp; omega)
termination_by l.length+r.length

end PhysicalPnp.VerifierSparseMask
