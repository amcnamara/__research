import PhysicalPnp.WitnessPreparationTape

/-! Copy any word returned by the writer past the original delimiter. Every
round and head movement is charged, including the final return to zero. -/
namespace PhysicalPnp.WitnessPreparation

open ConeLoader
open HistoryBoundaryNative (input_mark)
open private at_delimiter from PhysicalPnp.HistoryBoundaryPreparation

private def atSite (q : Q) (tape : ℤ → A) (j : ℕ) : Frame Q A := ⟨j,.inl q,tape⟩

private theorem east (P : Table Q A) (q : Q) (tape : ℤ → A) (p t : ℕ)
    (step : ∀j, p≤j → j<p+t → P.step (atSite q tape j)=atSite q tape (j+1)) :
    P.run (atSite q tape p) t=atSite q tape (p+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Table.run,ih (fun j lo hi=>step j lo (by omega)),step (p+t) (by omega) (by omega),Nat.add_assoc]

private theorem west (P : Table Q A) (q : Q) (tape : ℤ → A) (t : ℕ)
    (step : ∀j, j<t → P.step (atSite q tape (j+1))=atSite q tape j) :
    P.run (atSite q tape t) t=atSite q tape 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    calc
      _ = P.run (P.step (atSite q tape (t+1))) t := by rw [show t+1=1+t by omega,Table.run_add]; rfl
      _ = _ := by rw [step t (by omega)]; exact ih (fun j lt=>step j (by omega))

private theorem mark_copied (work : ℤ → Symbol a) (visible : ℤ → Mark) (k : ℕ) :
    Function.update (mem work visible k) (k:ℤ) {(mem work visible k k) with copied:=true} = mem work visible (k+1) := by
  funext j
  by_cases hit : j=(k:ℤ)
  · subst j; simp [mem]
  · rw [Function.update_of_ne hit]
    have same : (0≤j ∧ j<(k:ℤ)) ↔ (0≤j ∧ j<((k+1:ℕ):ℤ)) := by omega
    simp only [mem,same]

private theorem mark_visible (work : ℤ → Symbol a) (x pre : Word) (b : Bool) (k : ℕ) :
    let dest := ((x.length+1+pre.length:ℕ):ℤ)
    let m := mem work (layout x pre) k
    Function.update m dest {(m dest) with visible:=.bit b} = mem work (layout x (pre++[b])) k := by
  dsimp only
  rw [←append_bit]
  funext j
  by_cases hit : j=((x.length+1+pre.length:ℕ):ℤ)
  · subst j; simp [mem]
  · simp only [Function.update_of_ne hit,mem]

private theorem scan (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (vis : ℤ → Mark) (k : ℕ) :
    let m := mem work vis k
    (table E out).run (atSite .scan m 0) k=atSite .scan m k := by
  dsimp only
  apply east (table E out) .scan _ 0 k (step:=?_) |>.trans (by simp)
  intro j _ lt
  have h : (0:ℤ)≤j ∧ (j:ℤ)<k := by omega
  simp [atSite,Table.step,table,mem,h,Direction.offset,Function.update_eq_self]

private theorem to_origin (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (vis : ℤ → Mark) (k pos : ℕ) (q : Mode E.extraStates) (returning : q=.rewind ∨ q=.finish) :
    let m := mem work vis k
    (table E out).run (atSite q m pos) pos=atSite q m 0 := by
  dsimp only
  apply west
  intro j _
  have ne : (j:ℤ)+1≠0 := by omega
  rcases returning with rfl|rfl <;>
    simp [atSite,Table.step,table,mem,ne,Direction.offset,Function.update_eq_self]

private theorem join {P : Table Q A} {s t u : Frame Q A} {a b : ℕ}
    (first : P.run s a=t) (second : P.run t b=u) : P.run s (a+b)=u := by rw [Table.run_add,first,second]

private theorem round (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (x pre : Word) (b : Bool) (source : out (work (pre.length:ℤ))=.bit b) :
    let k:=pre.length
    let n:=x.length
    let m:=mem work (layout x pre) k
    (table E out).run (atSite .scan m 0) (2*k+2*n+3) = atSite .scan (mem work (layout x (pre++[b])) (k+1)) 0 := by
  let k := pre.length
  let n := x.length
  let P := table E out
  let old := mem work (layout x pre) k
  let mid := mem work (layout x pre) (k+1)
  let newMem := mem work (layout x (pre++[b])) (k+1)
  have start : P.run (atSite .scan old 0) k=atSite .scan old k := scan ..
  have take : P.step (atSite .scan old k) = atSite (.carry b) mid (k+1) := by
    have src : out (work (k:ℤ))=.bit b := source
    simp only [P,atSite,Table.step,table,old,mem,lt_self_iff_false,and_false,decide_false,Bool.false_eq_true,
      ↓reduceIte,src,Direction.offset,Nat.cast_add,Nat.cast_one]
    exact congrArg (Frame.mk _ _) (mark_copied work (layout x pre) k)
  have walk : P.run (atSite (.carry b) mid (k+1)) n = atSite (.carry b) mid (n+1+k) := by
    rw [show n+1+k=k+1+n by omega]
    apply east
    intro j _ before
    have has := occupied x pre j (by change j<n+1+k; omega)
    simp [P,atSite,Table.step,table,mid,mem,has,Direction.offset,Function.update_eq_self]
  have write : P.step (atSite (.carry b) mid (n+1+k)) = atSite .rewind newMem (n+k) := by
    have blank := first_blank x pre
    change layout x pre ((n+1+k:ℕ):ℤ)=.blank at blank
    simp only [P,atSite,Table.step,table,mid,mem,blank,ite_true,Direction.offset]
    congr 1
    · omega
    · exact mark_visible work x pre b (k+1)
  have back : P.run (atSite .rewind newMem (n+k)) (n+k) = atSite .rewind newMem 0 :=
    to_origin E out work _ _ _ _ (Or.inl rfl)
  have again : P.step (atSite .rewind newMem 0) = atSite .scan newMem 0 := by
    simp [P,atSite,Table.step,table,newMem,mem,Direction.offset,Function.update_eq_self]
  change P.run (atSite .scan old 0) (2*k+2*n+3) = atSite .scan newMem 0
  rw [show 2*k+2*n+3=((k+1+n)+1+(n+k))+1 by omega]
  exact join (join (join (join (join start (show P.run _ 1=_ from take)) walk) (show P.run _ 1=_ from write)) back)
    (show P.run _ 1=_ from again)

private theorem close (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (x pre : Word) (source : out (work (pre.length:ℤ))=.delimiter) :
    let k:=pre.length
    let m:=mem work (layout x pre) k
    (table E out).run (atSite .scan m 0) (2*k+2)=⟨0,.inr true,m⟩ := by
  let k:=pre.length
  let m:=mem work (layout x pre) k
  let P:=table E out
  have scanned : P.run (atSite .scan m 0) k=atSite .scan m k := scan ..
  have done_ : P.step (atSite .scan m k)=atSite .finish m k := by
    have src : out (work (k:ℤ))=.delimiter := source
    simp [P,atSite,Table.step,table,m,mem,src,Direction.offset,Function.update_eq_self]
  have home : P.run (atSite .finish m k) k=atSite .finish m 0 := to_origin E out work _ _ _ _ (Or.inr rfl)
  have end_ : P.step (atSite .finish m 0)=⟨0,.inr true,m⟩ := by
    simp [P,atSite,Table.step,table,m,mem,Direction.offset,Function.update_eq_self]
  change P.run (atSite .scan m 0) (2*k+2)=_
  rw [show 2*k+2=(k+1+k)+1 by omega,Table.run,Table.run_add,Table.run,scanned,done_,home,end_]

def copyTime (n k t : ℕ) := t^2+2*(n+k+2)*t+2*k+2

private theorem copy_rest (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (x pre rest : Word) (source : out ∘ work=layout (pre++rest) []) :
    let P:=table E out
    P.run (atSite .scan (mem work (layout x pre) pre.length) 0) (copyTime x.length pre.length rest.length)=
        ⟨0,.inr true,mem work (layout x (pre++rest)) (pre++rest).length⟩ := by
  induction rest generalizing pre with
  | nil =>
    simpa [copyTime] using close E out work x pre (by simpa [Function.comp_def,at_delimiter] using congrFun source (pre.length:ℤ))
  | cons b rest ih =>
    have take : out (work (pre.length:ℤ))=.bit b := by
      have h := input_mark (pre++b::rest) [] ⟨pre.length,by simp⟩
      exact (congrFun source _).trans (by simpa using h)
    have one := round E out work x pre b take
    have more := ih (pre++[b]) (by simpa using source)
    have time : copyTime x.length pre.length (b::rest).length =
        2*pre.length+2*x.length+3+copyTime x.length (pre++[b]).length rest.length := by simp [copyTime]; ring
    dsimp only at *
    rw [time,Table.run_add,one]
    simpa using more

/-- Exact cost of appending the output of a finished writer to an immutable input. -/
theorem copy (E : Machine) (out : Symbol E.workSymbols → Mark) (work : ℤ → Symbol E.workSymbols)
    (x y : Word) (source : out ∘ work=layout y []) :
    (table E out).run ⟨0,.inl .scan,mem work (layout x []) 0⟩ (copyTime x.length 0 y.length)=
        ⟨0,.inr true,mem work (layout x y) y.length⟩ := by
  simpa [atSite] using copy_rest E out work x [] y (by simpa using source)

end PhysicalPnp.WitnessPreparation
