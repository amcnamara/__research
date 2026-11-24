import PhysicalPnp.HistoryBoundaryDependRaw
import PhysicalPnp.HistoryBoundaryDependUnits
import PhysicalPnp.OraclePhysicalDiagonal

/-! The ordinary input consists of repeated copies of the same positive unit.
Checking the all-true assignment already solves every member. Even the
exact-length dependency search retains each certificate bit and makes
exponentially many calls to the original local verifier on these files. -/
namespace PhysicalPnp.HistoryBoundaryDepend

open HistoryBoundaryDegree (result trajectory trajectory_eq)

/-- On the fixed-length cube a unique witness makes every coordinate
individually essential, including any zero-valued syntax markers. -/
theorem all_of_unique (D : LocalDevice) [DecidableEq D.State] (x chosen : Word) (w d : ℕ)
    (len : chosen.length=w) (unique : ∀ v : Word, v.length=w → (result D x v d=true ↔ v=chosen)) :
    active D x w d=Finset.range w := by
  ext j
  constructor
  · exact fun h => Finset.mem_range.mpr (slots_lt _ _ _ j h)
  · intro h
    have hj : j<chosen.length := len ▸ Finset.mem_range.mp h
    let other := chosen.set j (!chosen[j])
    have otherLen : other.length=w := by simp [other,len]
    have different : other≠chosen := by
      intro eq
      have bitEq := congrArg (fun a : Word => a[j]?) eq
      change (chosen.set j (!chosen[j]))[j]?=chosen[j]? at bitEq
      rw [List.getElem?_set_self hj,List.getElem?_eq_getElem hj] at bitEq
      cases chosen[j] <;> simp_all
    apply essential_mem D x other chosen w d j otherLen.le len.le
    · exact fun i ne => List.getElem?_set_ne ne.symm
    · have on := (unique chosen len).mpr rfl
      have off := (unique other otherLen).not.mpr different
      exact fun eq => off (eq.trans on)

private theorem mask_subset (js : List ℕ) (s : Finset ℕ) (hs : s∈masks js) : ∀ j∈s,j∈js := by
  induction js generalizing s with
  | nil =>
    have empty : s=∅ := by simpa [masks] using hs
    simp [empty]
  | cons a js ih =>
    rcases List.mem_append.mp hs with old | written
    · exact fun j hj => List.mem_cons_of_mem _ (ih s old j hj)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp written
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|inside
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih t ht j inside)

/-- False-first enumeration tries the entire suffix cube with all earlier
coordinates set false before moving to any other prefix. -/
private theorem mask_prefix (js : List ℕ) (k : ℕ) : ∃ tail,masks js=masks (js.drop k)++tail := by
  induction k generalizing js with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    cases js with
    | nil => exact ⟨[],by simp⟩
    | cons j js =>
      obtain ⟨tail,split⟩ := ih js
      refine ⟨tail++(masks js).map (insert j),?_⟩
      rw [List.drop_succ_cons]
      exact (congrArg (fun a => a++(masks js).map (insert j)) split).trans (List.append_assoc ..)

private theorem bits_range (n : ℕ) : bitsAt (Finset.range n) n=List.range n := by
  rw [bitsAt,Finset.sort_range,List.filter_eq_self]
  exact fun _ h => decide_eq_true (List.mem_range.mp h)

private theorem scan_prefix (test : Word → Bool) (first tail : List Word) (miss : ∀v∈first,test v=false) :
    first.length ≤ (scan test (first++tail)).2 := by
  induction first with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    simp only [List.length_cons,List.cons_append,scan,miss v List.mem_cons_self,Bool.false_eq_true,if_false]
    exact Nat.succ_le_succ (ih (fun a ha => miss a (List.mem_cons_of_mem _ ha)))

namespace Raw

theorem units_active (n : ℕ) : let x := Units.input n; active source x x.length (horizon x.length)=Finset.range x.length := by
  let x := Units.input n
  have len := (Units.length n).2.trans (Units.length n).1.symm
  apply all_of_unique source x (Units.witness n) _ _ len
  intro z hz
  rw [response x z hz.le,Units.accepts_iff]

theorem units_answer (n : ℕ) : (run (Units.input n)).witness=some (Units.witness n) := by
  cases h : (run (Units.input n)).witness with
  | none =>
    have sat := (correct (Units.input n)).trans (Units.satisfiable n)
    simp [h] at sat
  | some z =>
    obtain ⟨len,valid,_⟩ := returned _ _ h
    rw [(Units.unique n z len).mp valid]

/-- The input length is L=5(n+1)+1. Every original witness position is
retained, and at least 2^(L-3) full local trajectories are actually tried.
The count includes only attempts before the first successful return. -/
theorem units_slow (n : ℕ) :
    let x := Units.input (n+1)
    (run x).relevant=x.length ∧ 2^(x.length-3) ≤ (run x).trajectories := by
  let x := Units.input (n+1)
  let m := x.length
  change (run x).relevant=m ∧ 2^(m-3)≤(run x).trajectories
  have live : active source x m (horizon m)=Finset.range m := units_active (n+1)
  constructor
  · rw [relevant,live,Finset.card_range]
  · let test := fun z : Word => (trajectory source x z (horizon m)).1
    change 2^(m-3)≤(run x).trajectories
    rw [visits x,live]
    let js := (List.range m).drop 3
    let earlier := (masks js).map (fill m)
    obtain ⟨tail,cut⟩ := mask_prefix (List.range m) 3
    have schedule : group (Finset.range m) m=earlier++tail.map (fill m) := by
      simp only [group,bits_range,cut,List.map_append,earlier,js]
    have no (z : Word) (hz : z∈earlier) : test z=false := by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      have absent : 2∉s := by
        intro h
        obtain ⟨a,ha,eq⟩ := List.getElem_of_mem (mask_subset js s hs 2 h)
        simp only [js,List.getElem_drop,List.getElem_range] at eq
        omega
      apply Bool.eq_false_iff.mpr
      intro ok
      have on : result source x (fill m s) (horizon m)=true := by
        simpa only [test,trajectory_eq] using ok
      rw [response x _ (by simp [m]),Units.accepts_iff] at on
      have bitEq := congrArg (fun a : Word => a[2]?) on
      have long : 2<m := by change 2<(Units.input (n+1)).length; rw [(Units.length _).1]; omega
      have marked : (Units.witness (n+1))[2]?=some true := rfl
      simp [fill,List.getElem?_ofFn,long,absent,marked] at bitEq
    have count : earlier.length=2^(m-3) := by simp [earlier,js,mask_count]
    rw [schedule,←count]
    exact scan_prefix test earlier _ no

/-- A single fixed assignment can be checked directly against the public
clauses. No certificate search is necessary for the repeated-unit family. -/
def testAllTrue (x : Word) : Bool := (HistoryCNF.parse x).any (fun f => f.eval (fun _ => true))

theorem testAllTrue_sound (x : Word) (hit : testAllTrue x=true) : HistoryCNF.binarySATLanguage x=true := by
  apply (HistoryCNF.binarySATLanguage_correct x).mpr
  cases h : HistoryCNF.parse x with
  | none => simp [testAllTrue,h] at hit
  | some f => exact ⟨f,h,fun _ => true,by simpa [testAllTrue,h] using hit⟩

theorem units_all_true (n : ℕ) : testAllTrue (Units.input n)=true := by
  rw [testAllTrue,←Units.serialized,BinarySATRaw.parse_code]
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Beyond every requested file length, this particular solver exceeds any
given polynomial cap on trajectory requests, even after exact-length pruning. -/
theorem units_exceed (p : Polynomial ℕ) (minimumLength : ℕ) :
    ∃ n : ℕ, let x := Units.input (n+1)
      minimumLength<x.length ∧ p.eval x.length<(run x).trajectories := by
  let lengthPolynomial : Polynomial ℕ := 5*Polynomial.X+6
  obtain ⟨n,large,faster⟩ := OraclePhysical.fresh_length (p.comp lengthPolynomial) minimumLength
  let x := Units.input (n+1)
  have size : x.length=5*n+6 := (Units.length (n+1)).1.trans (by omega)
  have measured : p.eval x.length<2^n := by
    simpa [Polynomial.eval_comp,lengthPolynomial,size] using faster
  have cost := (units_slow n).2
  have compare : n≤x.length-3 := by omega
  have far : minimumLength<x.length := by omega
  exact ⟨n,far,measured.trans_le ((Nat.pow_le_pow_right (by decide) compare).trans cost)⟩

end Raw
end PhysicalPnp.HistoryBoundaryDepend
