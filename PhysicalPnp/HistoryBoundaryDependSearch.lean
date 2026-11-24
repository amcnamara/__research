import PhysicalPnp.HistoryBoundaryDepend
import PhysicalPnp.HistoryBoundaryDependWords
import PhysicalPnp.HistoryBoundaryDegreeTrials

/-! A source-level SAT search that computes its own relevant boundary
positions. The verifier, its public input, the witness cap and the horizon
determine the search. No accepting trajectory or decomposition is supplied. -/
namespace PhysicalPnp.HistoryBoundaryDepend

open private Source Source.fixed Source.cert source from PhysicalPnp.HistoryCNF
open HistoryBoundaryDegree (result trajectory trajectory_eq)

private theorem source_mark (x z : Word) (w : ℕ) (short : z.length≤w) (i : ℤ) :
    layout x z i = match source x w i with
      | .fixed m => m
      | .cert j => (z[j.val]?.map Mark.bit).getD .blank := by
  let pre := x.map Mark.bit ++ [.delimiter]
  change (if i<0 then _ else ((pre++z.map Mark.bit)[i.toNat]?).getD .blank) =
    match (if i<0 then .fixed .blank else if h : i.toNat<pre.length then .fixed pre[i.toNat]
     else if h : i.toNat-pre.length<w then .cert ⟨_,h⟩ else .fixed .blank : Source w) with
    | .fixed m => m | .cert j => (z[j.val]?.map Mark.bit).getD .blank
  by_cases neg : i<0
  · simp [neg]
  simp only [if_neg neg]
  by_cases before : i.toNat<pre.length
  · simp [before,List.getElem?_append_left before,List.getElem?_eq_getElem before]
  simp only [dif_neg before,List.getElem?_append_right (Nat.le_of_not_lt before),List.getElem?_map]
  by_cases slot : i.toNat-pre.length<w
  · simp [slot]
  · have beyond : z.length ≤ i.toNat-pre.length := by omega
    simp [slot,List.getElem?_eq_none beyond]

def boundary (D : LocalDevice) [DecidableEq D.State] (x : Word) (w : ℕ) (i : ℤ) : Finset D.State :=
  let load := D.load (decide (i=0))
  match source x w i with
  | .fixed m => {load m}
  | .cert _ => {load .blank,load (.bit false),load (.bit true)}

private theorem loaded (D : LocalDevice) [DecidableEq D.State] (x z : Word) (w : ℕ) (short : z.length≤w) (i : ℤ) :
    Verification.loadPair D x z i ∈ boundary D x w i := by
  rw [Verification.loadPair,source_mark x z w short i]
  cases cell : source x w i with
  | fixed m => simp [boundary,cell]
  | cert j =>
    cases h : z[j.val]? with
    | none => simp [boundary,cell,h]
    | some v => cases v <;> simp [boundary,cell,h]

def slots (x : Word) (w : ℕ) (cells : Finset ℤ) : Finset ℕ := cells.biUnion fun i =>
  match source x w i with | .fixed _ => ∅ | .cert j => {j.val}

theorem slots_lt (x : Word) (w : ℕ) (cells : Finset ℤ) : ∀ j∈slots x w cells,j<w := by
  intro j h
  obtain ⟨i,_,slot⟩ := Finset.mem_biUnion.mp h
  cases tag : source x w i with
  | fixed m => simp [tag] at slot
  | cert t =>
    have eq : j=t.val := by simpa [tag] using slot
    exact eq ▸ t.isLt

def plan (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) : Plan :=
  build D.tick D.read d (boundary D x w)

def active (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) : Finset ℕ :=
  slots x w (plan D x w d).needed

/-- All changes to an unmarked position preserve the verdict, including
changing an actual bit to an absent (blank) certificate cell. -/
theorem same_on (D : LocalDevice) [DecidableEq D.State] (x v z : Word) (w d : ℕ)
    (hv : v.length≤w) (hz : z.length≤w) (eq : ∀ j∈active D x w d, v[j]?=z[j]?) :
    result D x v d=result D x z d := by
  apply sound D.tick D.read d (boundary D x w) _ _ (fun i _ => loaded D x v w hv i)
    (fun i _ => loaded D x z w hz i)
  intro i hi
  simp only [Verification.loadPair,source_mark x v w hv,source_mark x z w hz]
  cases tag : source x w i with
  | fixed m => rfl
  | cert j =>
    have live : j.val∈active D x w d := Finset.mem_biUnion.mpr ⟨i,hi,by simp [tag]⟩
    simp [eq j.val live]

theorem essential_mem (D : LocalDevice) [DecidableEq D.State] (x v z : Word) (w d j : ℕ)
    (hv : v.length≤w) (hz : z.length≤w) (outside : ∀ i, i≠j → v[i]?=z[i]?)
    (changes : result D x v d ≠ result D x z d) : j∈active D x w d := by
  by_contra absent
  exact changes (same_on D x v z w d hv hz (fun i hi => outside i (fun e => absent (e ▸ hi))))

structure Report where
  witness : Option Word
  relevant : ℕ
  rangeCells : ℕ
  sensitivityCells : ℕ
  trajectories : ℕ
  ruleCalls : ℕ
  deriving Repr

def solve (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) : Report :=
  let p := plan D x w d
  let keep := slots x w p.needed
  let result := scan (fun z => (trajectory D x z d).1) (trials keep)
  ⟨result.1,keep.card,p.forward,p.backward,result.2,result.2*d^2⟩

theorem witness_sound (D : LocalDevice) [DecidableEq D.State] (x z : Word) (w d : ℕ)
    (found : (solve D x w d).witness=some z) : z.length≤w ∧ result D x z d=true := by
  let keep := active D x w d
  change (scan _ (trials keep)).1=some z at found
  rw [scan_find] at found
  exact ⟨trial_bound (slots_lt x w _) (List.mem_of_find?_eq_some found),
    by simpa only [trajectory_eq] using List.find?_some (p:=fun v => (trajectory D x v d).1) found⟩

theorem complete (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    (solve D x w d).witness.isSome=true ↔ ∃ z : Word,z.length≤w ∧ result D x z d=true := by
  let keep := active D x w d
  change (scan _ (trials keep)).1.isSome=true ↔ _
  rw [scan_find,List.find?_isSome]
  simp only [trajectory_eq]
  constructor
  · rintro ⟨z,hz,yes⟩
    exact ⟨z,trial_bound (slots_lt x w _) hz,yes⟩
  · rintro ⟨z,short,yes⟩
    obtain ⟨v,includes,small,eq⟩ := representative keep z
    exact ⟨v,includes,(same_on D x v z w d (small.trans short) short eq).trans yes⟩

theorem file (D : LocalDevice) [DecidableEq D.State] (e : D.State ≃ Fin h) (x : Word) (w d z : ℕ)
    (width : d=x.length+w+z) : (solve D x w d).witness.isSome =
      HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x w d z) := by
  apply Bool.eq_iff_iff.mpr
  rw [complete,HistoryCNF.binarySATLanguage_correct,HistoryWriter.Logical.sat_iff _ _ _ _ _ _ width,
    HistoryCNF.encode_sat_iff]
  rfl

theorem costs (D : LocalDevice) [DecidableEq D.State] (x : Word) (w d : ℕ) :
    let o := solve D x w d
    o.rangeCells=d^2 ∧ o.sensitivityCells≤d^2 ∧ o.trajectories≤(o.relevant+1)*2^o.relevant ∧
      o.ruleCalls=o.trajectories*d^2 := by
  let keep := active D x w d
  have prep := work D.tick D.read d (boundary D x w)
  exact ⟨prep.1,prep.2,(scan_le _ (trials keep)).trans (trial_bound_count keep),rfl⟩

end PhysicalPnp.HistoryBoundaryDepend
