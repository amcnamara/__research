import PhysicalPnp.HistoryBoundaryDependSearch
import PhysicalPnp.HistoryBoundaryDegreeGrowth
import PhysicalPnp.HistoryHornSlow

/-! The dependency tracker removes every witness slot of the original
rejecting native machine. On a growing AND history every certificate bit
really matters, and many trajectories precede the only solution. -/
namespace PhysicalPnp.HistoryBoundaryDepend

open HistoryBoundaryDegree (result trajectory trajectory_eq)
open HistoryWriter.Horn (reject)
open private Source Source.fixed Source.cert source from PhysicalPnp.HistoryCNF

private def dark (s : reject.Site) : Prop := s.1.2≠some (.halt true) ∧ s.2=false

private theorem safe_send (cell : reject.Cell) (i : Direction) (off : cell.2≠some (.halt true)) :
    reject.sendHead cell i ≠ some (.halt true) := by
  rcases cell with ⟨t,q⟩
  cases q with
  | none => simp [Machine.sendHead]
  | some q =>
    cases q with
    | live c => cases i <;> simp [Machine.sendHead,Machine.action,reject]
    | halt b => cases b <;> cases i <;> simp_all [Machine.sendHead,Machine.action]

private theorem dark_closed (l c r : reject.Site) (hl : dark l) (hc : dark c) (hr : dark r) :
    dark (reject.signalRule l c r) := by
  have safeOr {a b : Option (Control reject.extraStates)} (ha : a≠some (.halt true)) (hb : b≠some (.halt true)) :
      a.or b≠some (.halt true) := by cases a <;> simp_all
  refine ⟨safeOr (safe_send _ _ hl.1) (safeOr (safe_send _ _ hc.1) (safe_send _ _ hr.1)),?_⟩
  simp [Machine.signalRule,Machine.emits,hl.2,hc.2,hr.2,hc.1]

private theorem reject_plan (x : Word) (w d : ℕ) : (plan reject.device x w d).needed=∅ := by
  apply empty_of_invariant _ _ dark dark_closed (fun _ _ ha hb => ha.2.trans hb.2.symm)
  intro i _ a ha
  have each (m : Mark) : dark (reject.device.load (decide (i=0)) m) := by
    by_cases h : i=0 <;> simp [dark,Machine.device,h]
  cases cell : source x w i with
  | fixed m =>
    have exactState : a=reject.device.load (decide (i=0)) m := by simpa [boundary,cell] using ha
    exact exactState ▸ each m
  | cert j =>
    simp only [boundary,cell,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> exact each _

/-- This is the native one-step rejector used by the exponential Horn-DPLL
control. Even when its time and witness cap are padded, just one trajectory
is requested by the public source algorithm. -/
theorem reject_pruned (x : Word) (w d : ℕ) :
    (solve reject.device x w d).relevant=0 ∧ (solve reject.device x w d).trajectories=1 ∧
    (solve reject.device x w d).witness=none := by
  have run : (reject.run (reject.initial x []) 1).control=.halt false := rfl
  have no : result reject.device x [] d=false := by
    unfold result
    rw [Verification.machine_load_pair]
    exact
      reject.reject_stays_dark (reject.initial x []) run d 0
  simp [solve,reject_plan,slots,scan,trajectory_eq,no]

/-- On precisely the same tuple-named words, the raw brancher and the source
search return no. Their counters refer to their respective algorithms. -/
theorem horn_comparison (x : Word) (k : ℕ) :
    let y := HistoryWriter.Horn.control k x
    let d := 2*((1+HistoryWriter.Horn.delay k).eval x.length + x.length + x.length + 1)+1
    let p := solve reject.device x x.length d
    HistoryCNF.binarySATLanguage y=false ∧ 6^x.length ≤ (HistoryWriter.Horn.read y).2 ∧
      p.relevant=0 ∧ p.trajectories=1 ∧ p.witness=none := by
  have old := HistoryWriter.Horn.control_result x k
  exact ⟨old.2.2.1,old.2.2.2,reject_pruned x _ _⟩

open HistoryBoundaryConjunction (device)

local instance : DecidableEq device.State := inferInstanceAs (DecidableEq Bool)

theorem all_and_positions (d : ℕ) : active device [] d d=Finset.range d := by
  ext j
  constructor
  · exact fun h => Finset.mem_range.mpr (slots_lt _ _ _ j h)
  · intro h
    have hj := Finset.mem_range.mp h
    let z := List.replicate d true
    let v := List.ofFn (fun i : Fin d => decide (i.val≠j))
    have zv : z.length≤d := by simp [z]
    have vv : v.length≤d := by simp [v]
    have eq (i : ℕ) (ne : i≠j) : z[i]?=v[i]? := by
      by_cases short : i<d <;> simp [z,v,List.getElem?_ofFn,List.getElem?_replicate,short,ne]
    have yes : result device [] z d=true := (HistoryBoundaryConjunction.accepts_exactly_ones _ _ zv).mpr rfl
    have no : result device [] v d=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have all_ := (HistoryBoundaryConjunction.accepts_exactly_ones _ _ vv).mp hit
      have diff := congrArg (fun a : Word => a[j]?) all_
      simp [v,List.getElem?_ofFn,List.getElem?_replicate,hj] at diff
    exact essential_mem device [] z v d d j zv vv eq (by simp [yes,no])

private theorem scan_before (test : Word → Bool) (earlier tail : List Word) (no : ∀ v∈earlier, test v=false) :
    (scan test (earlier++tail)).2=earlier.length+(scan test tail).2 := by
  induction earlier with
  | nil => simp
  | cons z zs ih =>
    simp only [List.cons_append,scan,no z List.mem_cons_self,Bool.false_eq_true,if_false,List.length_cons]
    rw [ih (fun a h => no a (List.mem_cons_of_mem _ h))]
    omega

private theorem prefix_count (active : Finset ℕ) (d : ℕ) (has : ∀ i<d,i∈active) :
    2^d ≤ ((List.range (d+1)).flatMap (group active)).length := by
  rw [List.range_succ,List.flatMap_append,List.length_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,group_count]
  have sub : Finset.range d ⊆ (bitsAt active d).toFinset := by
    intro i hi
    simp [bitsAt,Finset.mem_range.mp hi,has i (Finset.mem_range.mp hi)]
  have many := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_range] at many
  have powLe := Nat.pow_le_pow_right (by decide : 0<2) many
  omega

/-- The first 2^d attempts already fail on shorter lengths. The ordered
all-ones strategy solves this identical SAT instance in one trajectory. -/
theorem nonlinear_slow (d : ℕ) :
    2^d ≤ (solve device [] (d+1) (d+1)).trajectories ∧
    HistoryBoundaryMonotone.evaluate device [] (d+1) (d+1)=(true,(d+1)^2) ∧
    (solve device [] (d+1) (d+1)).witness=some (List.replicate (d+1) true) := by
  let live := Finset.range (d+1)
  let test := fun z : Word => (trajectory device [] z (d+1)).1
  let earlier : List Word := (List.range (d+1)).flatMap (group live)
  have no (v : Word) (member : v∈earlier) : test v=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨m,hm,hv⟩ := List.mem_flatMap.mp member
    have small := List.mem_range.mp hm
    have len := mem_group_length live m v hv
    have hit : result device [] v (d+1)=true := by simpa [test,trajectory_eq] using yes
    have long := congrArg List.length ((HistoryBoundaryConjunction.accepts_exactly_ones _ _ (by omega)).mp hit)
    simp_all
  have schedule : trials live = earlier ++ group live (d+1) := by
    have cuts : lengths live=List.range ((d+1)+1) := by
      simp [lengths,live,Finset.sort_range,List.range_succ_eq_map]
    rw [trials,cuts,List.range_succ,List.flatMap_append]
    simp [earlier]
  constructor
  · change 2^d≤(scan test (trials (active device [] (d+1) (d+1)))).2
    rw [all_and_positions,schedule,scan_before _ _ _ no]
    exact (prefix_count live d (fun i hi => Finset.mem_range.mpr (by omega))).trans (Nat.le_add_right _ _)
  · refine ⟨(HistoryBoundaryConjunction.all_lengths _).2,?_⟩
    cases h : (solve device [] (d+1) (d+1)).witness with
    | none =>
      have sat := (file device HistoryBoundaryCorrelations.labels [] (d+1) (d+1) 0 (by simp)).trans
        (HistoryBoundaryConjunction.all_lengths _).1
      simp [h] at sat
    | some z =>
      obtain ⟨lim,accept⟩ := witness_sound _ _ _ _ _ h
      rw [(HistoryBoundaryConjunction.accepts_exactly_ones _ _ lim).mp accept]

end PhysicalPnp.HistoryBoundaryDepend
