import FiniteColdBlock
import FiveRowPartition

/-! The true ordinary loss of the integer-addressed five-row printer. -/
namespace FiveRow.Thermal
open IndependentBlockSum

def otherSections (d : Printer) : Nat := if d = .bare then 1023 else 8191

theorem private_section_count (d : Printer) : (sections d).length = otherSections d+1 := by
  let c : Row Unit := ⟨pos (),pos (),pos ()⟩
  let x : Unit → Bool := fun _ => false
  have count := (sections_sum 1 1 d (0 : Fin 1) c x false).trans
    (blockPartition 1 1 d (0 : Fin 1) c x false)
  simp only [rowsWeight_eq, Nat.one_pow, Nat.one_mul] at count
  change sumOn (sections d) (fun _ => 1) = 2*H 1 1 d (trueCount c x) at count
  rw [sumOn_const, Nat.mul_one] at count
  rw [count]
  cases d <;> decide

private theorem section_mem (d : Printer) (w : Aux d → Bool) : w ∈ sections d := by
  classical
  apply Classical.byContradiction
  intro absent
  have none : ((sections d).map (fun v => @ite Nat (v=w) (Classical.propDecidable _) 1 0)) =
      (sections d).map (fun _ => 0) := by
    apply List.map_congr_left
    intro v hv
    have ne : v≠w := fun eq => absent (eq ▸ hv)
    simp [ne]
  have once := sectionMultiplicity d w
  rw [none] at once
  change sumOn _ (fun _ => 0)=1 at once
  rw [sumOn_const,Nat.mul_zero] at once
  contradiction

def localLoss (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) (i : Fin s) (w : Aux d → Bool) :=
  loss (extend x root (fun _ => w)) (block d i (F i))

private theorem loss_length (cs : List (Row α)) (w : α → Bool) : loss w cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h : c.loss w ≤ 1 := by simp only [Row.loss,miss]; split <;> decide
    simp only [loss,List.length_cons]; omega

theorem private_block_cap (b : Nat) (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) (i : Fin s) (hb : 2≤b) (room : 2*b+otherSections d≤b*b) :
    let r := otherSections d
    let w := localRowsWeight 1 b d F x root i
    let cost := localLoss d F x root i
    (b+r)*sumOn (sections d) (fun z => w z*cost z) ≤
      ((b+r)*(F i).loss x+r)*sumOn (sections d) w := by
  let a := (block d i (F i)).length
  let cost := localLoss d F x root i
  let best := optimalCompletion d F x root
  have attained : cost (best i) = (F i).loss x := by
    have same : cost (best i) = loss (extend x root best) (block d i (F i)) := by cases d <;> rfl
    exact same.trans (block_attained d F i x root)
  have cap := unit_excitation_cap (sections d) cost a b ((F i).loss x) (otherSections d)
    (fun z _ => ⟨block_lower d i (F i) x root (fun _ => z), loss_length _ _⟩)
    ⟨best i, section_mem d (best i), attained⟩ (by rw [private_section_count]; omega) hb room
  have weights : localRowsWeight 1 b d F x root i = fun z => b^(a-cost z) := by
    funext z; simp [localRowsWeight,rowsWeight_eq,a,cost,localLoss]
  dsimp only
  rw [weights]
  exact cap

private theorem printed_score_list (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) (h : Completion s d) (indices : List (Fin s)) :
    loss (extend x root h) (indices.flatMap fun i => block d i (F i)) =
      score (localLoss d F x root) indices (indices.map h) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,loss_append,ih,List.map_cons,score]
    congr 1
    cases d <;> rfl

theorem source_loss_sum (cs : List ι) (F : ι → Row α) (x : α → Bool) :
    sumOn cs (fun i => (F i).loss x) = loss x (cs.map F) := by
  induction cs with
  | nil => rfl
  | cons i cs ih => exact congrArg ((F i).loss x + ·) ih

def completedMass (b : Nat) (d : Printer) (F : Fin s → Row (Fin q)) (x : Fin q → Bool)
    (root : Bool) :=
  sumOn (tuples (fun _ => sections d) (List.finRange s)) fun v =>
    rowsWeight 1 b (numberedWord x root (readTuple (s := s) v)) (numbered d F)

def markedMass (b : Nat) (d : Printer) (F : Fin s → Row (Fin q)) (x : Fin q → Bool)
    (root : Bool) :=
  sumOn (tuples (fun _ => sections d) (List.finRange s)) fun v =>
    let w := numberedWord x root (readTuple (s := s) v)
    rowsWeight 1 b w (numbered d F) * loss w (numbered d F)

private theorem scored_tuple (b : Nat) (d : Printer) (F : Fin s → Row (Fin q))
    (x : Fin q → Bool) (root : Bool) (v : List (Aux d → Bool))
    (hv : v ∈ tuples (fun _ => sections d) (List.finRange s)) :
    let w := numberedWord x root (readTuple (s := s) v)
    rowsWeight 1 b w (numbered d F) = weight (localRowsWeight 1 b d F x root) (List.finRange s) v ∧
    loss w (numbered d F) = score (localLoss d F x root) (List.finRange s) v := by
  let h := readTuple (s := s) v
  have reads : (fun z => numberedWord x root h (number z))=extend x root h := by
    funext z; simp only [numberedWord,decode_number]
  have length : v.length=s := by simpa using tuple_length (fun _ => sections d) (List.finRange s) v hv
  dsimp only
  rw [numbered, weight_rename, loss_rename, reads, printed, printed_weight_list, printed_score_list,
    readTuple_map v length]
  exact ⟨rfl,rfl⟩

/-- Normalized conditional mean excess per source clause is at most r/(b+r),
where r+1 is the actual number of named private fillings of its block. -/
theorem numbered_private_mean (b : Nat) (d : Printer) (F : Fin s → Row (Fin q))
    (x : Fin q → Bool) (root : Bool) (hb : 2≤b) (room : 2*b+otherSections d≤b*b) :
    let r := otherSections d
    let base := loss x (sourceRows F)
    let z := completedMass b d F x root
    let m := markedMass b d F x root
    base*z≤m ∧ (b+r)*m≤((b+r)*base+s*r)*z := by
  let ids := List.finRange s
  let choices := fun _ : Fin s => sections d
  let w := localRowsWeight 1 b d F x root
  let c := localLoss d F x root
  let r := otherSections d
  let read := fun (v : List (Aux d → Bool)) => numberedWord x root (readTuple (s := s) v)
  let weightN := fun v => rowsWeight 1 b (read v) (numbered d F)
  let lossN := fun v => loss (read v) (numbered d F)
  have zEq : completedMass b d F x root = mass choices w ids := by
    apply congrArg List.sum; apply List.map_congr_left; intro v hv
    exact (scored_tuple b d F x root v hv).1
  have mEq : markedMass b d F x root = moment choices w c ids := by
    apply congrArg List.sum; apply List.map_congr_left; intro v hv
    exact congr (congrArg Nat.mul (scored_tuple b d F x root v hv).1)
      (scored_tuple b d F x root v hv).2
  have floor (v : List (Aux d → Bool)) :
      loss x (sourceRows F) ≤ lossN v := by
    apply (numberedPointwiseMinimum d F x root).1
    constructor
    · intro j
      change numberedWord x root _ (number (Name.source j : Name (Fin q) s d))=_
      simp [numberedWord,decode_number,extend]
    · change numberedWord x root _ (number (Name.anchor : Name (Fin q) s d))=_
      simp [numberedWord,decode_number,extend]
  constructor
  · change _ * sumOn _ weightN ≤ sumOn _ (fun v => weightN v * lossN v)
    rw [←sumOn_scale]
    apply sumOn_le; intro v _
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (weightN v) (floor v)
  · rw [mEq,zEq]
    have cap := moment_cap choices w c (b+r) (fun i => (b+r)*(F i).loss x+r)
      (fun i => private_block_cap b d F x root i hb room) ids
    simpa only [sumOn_add,sumOn_scale,sumOn_const,source_loss_sum,ids,List.length_finRange,sourceRows] using cap

end FiveRow.Thermal
