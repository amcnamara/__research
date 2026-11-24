import PhysicalPnp.ProjectionPaddingNative

/-! The inverse scans the header on the input itself. Its finite control is
independent of the exponent, the number of digit pairs and the input length. -/
namespace PhysicalPnp.ProjectionPadding

open HistoryWriter HistoryWriter.Stream HistoryWriter.RecordCode
open private delimiter from PhysicalPnp.MachineReduction

private inductive Label (Q : Type) | scan (q : Q) | send (b : Bool) (q : Q) deriving Fintype

private def graph (step : Q→Bool→Q×Option Bool) : Graph Unit (Label Q)
  | .scan q => .point () (fun v=>match v.raw with
      | .bit b => let r:=step q b
                  .bump (some (r.2.elim (.scan r.1) (fun c=>.send c r.1)))
      | _ => .stay none)
  | .send b q => .emit b (some (.scan q))

private def bank (i : ℕ) (w : Word) : Bank Unit := ⟨fun _=>i,w⟩

private def act (step : Q→Bool→Q×Option Bool) (q : Q) : Word→Word
  | [] => []
  | b::xs => (step q b).2.toList ++ act step (step q b).1 xs

private theorem advance (i : ℕ) (w : Word) :
    Stream.set (bank i w) () (i+1)=bank (i+1) w := by
  have hh : Function.update (fun _ : Unit=>i) () (i+1) = fun _=>i+1 := by funext u; cases u; simp
  simp [Stream.set,bank,hh]

private theorem sweep (step : Q→Bool→Q×Option Bool) (q : Q) (before tail out : Word) :
    ∃ t≤2*tail.length+1,∃c,Path (graph step) (before++tail) (some (.scan q)) (bank before.length out) t none c ∧
      c.out=out++act step q tail := by
  induction tail generalizing q before out with
  | nil =>
    refine ⟨1,by simp,bank before.length out,?_,by simp [act,bank]⟩
    apply Path.step
    simpa [graph,next,view,bank,delimiter] using
      (Path.nil (G:=graph step) (x:=before) none (bank before.length out))
  | cons b xs ih =>
    have inputEq : (before++[b])++xs=before++b::xs := by simp
    have site : layout (before++b::xs) [] (before.length:ℤ)=.bit b := by
      have at_:=Loader.layout_at (before++b::xs) ⟨before.length,by simp⟩
      simpa using at_
    cases mark : (step q b).2 with
    | none =>
      obtain ⟨t,ht,c,h,hout⟩:=ih (step q b).1 (before++[b]) out
      rw [inputEq] at h
      refine ⟨t+1,by simp; omega,c,Path.step ?_,by simpa [act,mark] using hout⟩
      simpa [graph,next,view,site,bank,mark,advance] using h
    | some v =>
      obtain ⟨t,ht,c,h,hout⟩:=ih (step q b).1 (before++[b]) (out++[v])
      rw [inputEq] at h
      refine ⟨t+1+1,by simp; omega,c,Path.step ?_,by simpa [act,mark,List.append_assoc] using hout⟩
      have send : Path (graph step) (before++b::xs) (some (.send v (step q b).1))
          (bank (before.length+1) out) (t+1) none c := by
        apply Path.step
        simpa [graph,next,bank,push] using h
      simpa [graph,next,view,site,bank,mark,advance] using send

inductive Stage | begin | literal | sign | tag | digit | second | polarity | nameEnd | clauseEnd | copy
  deriving DecidableEq, Fintype

private def step : Stage→Bool→Stage×Option Bool
  | .begin,_ => (.literal,none) | .literal,_ => (.sign,none) | .sign,_ => (.tag,none)
  | .tag,true => (.digit,none) | .digit,_ => (.tag,none) | .tag,false => (.second,none)
  | .second,_ => (.polarity,none) | .polarity,_ => (.nameEnd,none) | .nameEnd,_ => (.clauseEnd,none)
  | .clauseEnd,_ => (.copy,none) | .copy,b => (.copy,some b)

/-- Walk arbitrarily long padding in tail position, then return the intact
suffix when the finite scanner enters its copying state. -/
private def skipHeader : Stage → Word → Word
  | .copy, xs => xs
  | _, [] => []
  | q, b::xs => skipHeader (step q b).1 xs

private theorem skip_correct (q : Stage) (xs : Word) : skipHeader q xs=act step q xs := by
  induction xs generalizing q with
  | nil => cases q <;> rfl
  | cons b xs ih =>
    have copy_short : skipHeader .copy xs=xs := by cases xs <;> rfl
    have copied : xs=act step .copy xs := copy_short.symm.trans (ih .copy)
    cases q <;> cases b <;> simp [skipHeader,act,step,ih,copied.symm]

def strip (y : Word) : Word := skipHeader .begin y

theorem strip_prepend (k : ℕ) (x : Word) : strip (prepend k x)=x := by
  have cp (xs : Word) : act step .copy xs=xs := by induction xs <;> simp_all [act,step]
  have skip (n : ℕ) (s : Word) : act step .tag (blank n++s)=act step .tag s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show blank (n+1)=[true,false]++blank n by simp [blank,tokens,List.replicate_succ]]
      exact ih
  rw [strip,skip_correct]
  change act step .begin (header k++x)=x
  simp only [header,List.append_assoc,List.cons_append,List.nil_append,act,step,Option.toList_none]
  rw [skip]
  simpa only [act,step,Option.toList_none,List.nil_append] using cp x

theorem strip_record (d : ℕ) (x : Word) : strip (record d x)=x := strip_prepend _ _

theorem writes_strip : MachineReduction.Writes strip := by
  apply Stream.writes (graph step) (some (.scan .begin)) _ (2*Polynomial.X+1)
  intro y
  simpa [zero,bank,strip,skip_correct] using sweep step .begin [] y []

end PhysicalPnp.ProjectionPadding
