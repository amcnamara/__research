import PhysicalPnp.IncidenceBagColorFileReadGuardChart

/-! Recognize a twin-cycle shortcut from just a raw word. The syntactic
demand extraction proposes a shape and mask. The independent incidence-chart
validator checks that proposal before its specialized answer can be returned. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead.Guard

open Formula.Setup
open Work (Term Job)
open private collect_size parsed_length inspect inspect_work from PhysicalPnp.IncidenceBagColorFileRead

def parameter (m : ℕ) := (m-6)/4

private theorem parameter_dim (k : ℕ) : parameter (Cycle.size k*2)=k := by unfold parameter Cycle.size; omega

def asBits (a : Array Bool) (n : ℕ) : Bits n := fun i=>(a[i.val]?).getD false

private theorem from_bits (f : Bits n) : asBits (List.ofFn f).toArray n=f := by
  funext j; simp [asBits,j.isLt]

private theorem restore_bits (bs : Word) (n : ℕ) (size : n=bs.length) :
    List.ofFn (asBits bs.toArray n)=bs := by
  apply List.ext_getElem
  · simp [size]
  · intro i hi hj
    simp [asBits,hj]

def term (k : ℕ) (f : Bits (Cycle.size k*2)) : Term 0 0 :=
  Work.store (completed (Twins.graph k) 2 f)

private theorem typed_answer (k : ℕ) (f : Bits (Cycle.size k*2)) :
    verdict (Work.tree (term k f))=Twins.scan f := by
  rw [term,Work.tree_store]
  apply Bool.eq_iff_iff.mpr
  exact (completed_iff ..).trans ((Twins.scan_correct k f).symm)

private theorem exact_guard (x : Word) (t : Term 0 0) (passed : (validate x t (keys (slots t))).value=true) :
    verdict (Work.tree t)=HistoryCNF.binarySATLanguage x := by
  apply output_sound x t (keys (slots t))
  simp [checkedReport,passed,Work.read_value]

private def attempt (x : Word) (bs : Word) (k : ℕ) : Job (Option Bool) :=
  let vector:=bs.toArray
  let f:=asBits vector (Cycle.size k*2)
  let chart:=term k f
  let n:=sizeReport chart
  let ok:=validate x chart (keys n.value)
  /- One traversal builds the chart and a second stores its records. The
  k-cycle's four lifted edges per link and both layer copies require only a
  fixed number of list cells per vertex/edge. Tail-of-function lookups for
  demand bits or live slot numbers can descend at most bs.length frames.
  n.work counts the separate walk over the stored source. -/
  let mounting:=100*(bs.length+2)*(n.work+1)+4*(n.value+bs.length+1)
  if ok.value then
    let ans:=decidePairs bs
    ⟨some ans.value,mounting+ok.work+ans.work+1⟩
  else ⟨none,mounting+ok.work+1⟩

private theorem attempt_sound (x : Word) (bs : Word) (k : ℕ) (b : Bool) (sz:Cycle.size k*2=bs.length)
    (hit : (attempt x bs k).value=some b) : b=HistoryCNF.binarySATLanguage x := by
  let f:=asBits bs.toArray (Cycle.size k*2)
  let t:=term k f
  by_cases pass:(validate x t (keys (slots t))).value=true
  · have took : (decidePairs bs).value=b := by
      simpa only [attempt,size_value,show (validate x (term k (asBits bs.toArray (Cycle.size k*2)))
        (keys (slots (term k (asBits bs.toArray (Cycle.size k*2)))))).value=true from pass,
        if_true,Option.some.injEq] using hit
    have value : (decidePairs bs).value=Twins.scan f := (congrArg (fun z=>(decidePairs z).value)
      (restore_bits bs _ sz).symm).trans (decide_pairs f)
    exact took.symm.trans (value.trans ((typed_answer k f).symm.trans (exact_guard x t pass)))
  · have e: (validate x (term k (asBits bs.toArray (Cycle.size k*2)))
        (keys (slots (term k (asBits bs.toArray (Cycle.size k*2)))))).value≠true := pass
    simp [attempt,size_value,e] at hit

private theorem attempt_file (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (attempt (file (Twins.graph k) 2 f) (List.ofFn f) k).value=some (Twins.scan f) := by
  have check : (validate (file (Twins.graph k) 2 f) (term k f) (keys (slots (term k f)))).value=true :=
    dense_validate _
  simp only [attempt,size_value,from_bits,check,if_true,decide_pairs]

private def candidate (x : Word) (bs : Word) : Job (Option Bool) :=
  let m:=bs.length
  let k:=parameter m
  if Cycle.size k*2=m then
    let trial:=attempt x bs k
    ⟨trial.value,trial.work+3*m+8⟩
  else ⟨none,3*m+8⟩

def read (x : Word) : Job (Option Bool) :=
  let p:=FileRead.demand x
  match p.value with
  | none=>⟨none,p.work+1⟩
  | some bs=>let trial:=candidate x bs; ⟨trial.value,p.work+trial.work+1⟩

/-- Every reported yes or no, even on an unpromised original word, agrees
with its ordinary raw SAT semantics. -/
theorem sound (x : Word) (b : Bool) (hit : (read x).value=some b) : b=HistoryCNF.binarySATLanguage x := by
  cases raw:(FileRead.demand x).value with
  | none=>simp [read,raw] at hit
  | some bs=>
    by_cases sz:Cycle.size (parameter bs.length)*2=bs.length
    · exact attempt_sound x bs _ b sz (by simpa [read,raw,candidate,sz] using hit)
    · simp [read,raw,candidate,sz] at hit

theorem read_file (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (read (file (Twins.graph k) 2 f)).value=some (Twins.scan f) := by
  simp only [read,demand_file,candidate,List.length_ofFn,parameter_dim,if_true,attempt_file]

theorem raw_answer (k : ℕ) (f : Bits (Cycle.size k*2)) :
    let x:=file (Twins.graph k) 2 f
    (read x).value=some (HistoryCNF.binarySATLanguage x) :=
  (read_file k f).trans (congrArg some (sound _ _ (read_file k f)))

theorem malformed (x : Word) (bad : HistoryCNF.parse x=none) : (read x).value=none := by
  simp [read,FileRead.malformed x bad]

/-- Noncanonical numerals and other raw spellings with the very same parsed
literal lists have identical guard results. Their parsing costs may differ. -/
theorem same_parse (x y : Word) (same : HistoryCNF.parse x=HistoryCNF.parse y) :
    (read x).value=(read y).value := by
  have ds : (FileRead.demand x).value=(FileRead.demand y).value := by
    cases formula:HistoryCNF.parse y <;> simp [FileRead.demand,ClauseLocalBlocks.parseNames_value,same,formula]
  have valid (t : Term 0 0) (names : Array ℕ) : (validate x t names).value=(validate y t names).value :=
    Bool.eq_iff_iff.mpr (by rw [validate_iff,validate_iff,same])
  cases out:(FileRead.demand y).value with
  | none=>simp [read,ds,out]
  | some bs=>
    simp only [read,ds,out,candidate]
    split
    · simp only [attempt,valid]
      split <;> rfl
    · rfl

/-- An unsuccessful recognition falls through to the general SAT reader. -/
def solve (x : Word) : Job Bool :=
  let test:=read x
  match test.value with
  | some b=>⟨b,test.work+1⟩
  | none=>let complete:=defaultReport x; ⟨complete.value.getD false,test.work+complete.work+1⟩

theorem solved (x : Word) : (solve x).value=HistoryCNF.binarySATLanguage x := by
  cases check:(read x).value with
  | some b=>simpa [solve,check] using sound x b check
  | none=>
    cases parsed:HistoryCNF.parse x with
    | none=>
      have reject:HistoryCNF.binarySATLanguage x=false := Bool.eq_false_iff.mpr (by
        intro yes
        have sat:=(HistoryCNF.binarySATLanguage_correct x).mp yes
        simp [HistoryCNF.BinarySAT,parsed] at sat)
      simp [solve,check,default_value,parsed,reject]
    | some F=>simp [solve,check,default_value,parsed]

theorem accepted_charge (x : Word) (b : Bool) (won : (read x).value=some b) :
    (solve x).work=(read x).work+1 := by simp [solve,won]

end PhysicalPnp.IncidenceBag.Color.FileRead.Guard
