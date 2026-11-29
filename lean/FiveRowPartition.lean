import FiveRowThermal
import IndependentBlockSum

/-! Sum the literal row weights over all private assignments at fixed shared bits. -/
namespace FiveRow.Thermal

private def bitBranches (f : Bool → List α) := f false ++ f true

private def armBranches : (d : Printer) → (Arm d → List α) → List α
  | .bare, f => bitBranches fun r => bitBranches fun z => f ⟨r, z, fun h => nomatch h⟩
  | .decorated, f => bitBranches fun r => bitBranches fun z => bitBranches fun y =>
      f ⟨r, z, fun _ => y⟩

/-- Enumerate assignments to the private names of one actual clause block. -/
def sections (d : Printer) : List (Aux d → Bool) :=
  bitBranches fun p => bitBranches fun q => bitBranches fun r => bitBranches fun pad =>
    armBranches d fun e => armBranches d fun f => armBranches d fun g =>
      [sectionBits (triple p q r) (triple e f g) pad]

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem bitBranches_sum (f : Bool → List α) (g : α → Nat) :
    ((bitBranches f).map g).sum = sumBit (fun b => ((f b).map g).sum) := by
  simp only [bitBranches, List.map_append, sumAppend, sumBit]

private theorem armBranches_sum (d : Printer) (f : Arm d → List α) (g : α → Nat) :
    ((armBranches d f).map g).sum = sumArm d (fun e => ((f e).map g).sum) := by
  cases d <;> simp only [armBranches, bitBranches_sum, sumArm]
  apply congrArg sumBit
  funext r
  apply congrArg sumBit
  funext z
  congr 4

/-- The block sum enumerates exactly the terms in the verified one-clause mass. -/
theorem sections_sum (a b : Nat) (d : Printer) (i : Fin s) (c : Row α) (x : α → Bool)
    (root : Bool) :
    ((sections d).map (fun w => rowsWeight a b (extend x root (fun _ => w))
      (block d i c))).sum = literalMass a b d i c x root := by
  simp only [sections, bitBranches_sum, armBranches_sum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, literalMass]

/-- A tuple in clause order supplies every named auxiliary bit of the full print. -/
def readTuple (t : List (Aux d → Bool)) : Completion s d :=
  fun i => t.getD i.val (fun _ => false)

private theorem tuple_length (ds : β → List α) (bs : List β) (v : List α)
    (hv : v ∈ IndependentBlockSum.tuples ds bs) : v.length = bs.length := by
  induction bs generalizing v with
  | nil => simp [IndependentBlockSum.tuples] at hv; simp [hv]
  | cons b bs ih =>
    obtain ⟨_, _, v', hv', rfl⟩ : ∃ x ∈ ds b, ∃ w ∈ IndependentBlockSum.tuples ds bs,
        x :: w = v := by simpa [IndependentBlockSum.tuples] using hv
    simp [ih v' hv']

private theorem readTuple_map (v : List (Aux d → Bool)) (hl : v.length = s) :
    (List.finRange s).map (readTuple v) = v := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h₁ h₂
    simp [readTuple, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

private def localRowsWeight (a b : Nat) (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) (i : Fin s) (w : Aux d → Bool) :=
  rowsWeight a b (extend x root (fun _ => w)) (block d i (F i))

private theorem printed_weight_list (a b : Nat) (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) (h : Completion s d) (indices : List (Fin s)) :
    rowsWeight a b (extend x root h) (indices.flatMap fun i => block d i (F i)) =
    IndependentBlockSum.weight (localRowsWeight a b d F x root) indices (indices.map h) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, rowsWeight_append, ih, List.map_cons, IndependentBlockSum.weight]
    congr 1
    cases d <;> rfl

/-- The actual fixed-source, fixed-anchor sum over the full printed rows. -/
theorem printedPartition (a b : Nat) (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) :
    ((IndependentBlockSum.tuples (fun _ => sections d) (List.finRange s)).map (fun v =>
      rowsWeight a b (extend x root (readTuple v)) (printed d F))).sum =
    IndependentBlockSum.product ((List.finRange s).map fun i => 2 * H a b d (trueCount (F i) x)) := by
  let indices := List.finRange s
  let choices := fun (_ : Fin s) => sections d
  let lw :=  localRowsWeight a b d F x root
  have equal : (IndependentBlockSum.tuples choices indices).map (fun v =>
      rowsWeight a b (extend x root (readTuple v)) (printed d F)) =
      (IndependentBlockSum.tuples choices indices).map (IndependentBlockSum.weight lw indices) := by
    apply List.map_congr_left
    intro v hv
    have hl : v.length = s := by simpa [indices] using tuple_length choices indices v hv
    rw [printed, printed_weight_list, readTuple_map v hl]
  rw [equal, IndependentBlockSum.sumProduct]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (sections_sum a b d i (F i) x root).trans (blockPartition a b d i (F i) x root)


private def readArm (h : Aux d → Bool) (j : Slot) : Arm d :=
  ⟨h (.right j), h (.helper j), fun eq => h (.triangle j eq)⟩

private theorem section_eq (h : Aux d → Bool) (p q r pad : Bool) (e f g : Arm d) :
    sectionBits (triple p q r) (triple e f g) pad = h ↔
      g = readArm h .third ∧ f = readArm h .second ∧ e = readArm h .first ∧
      pad = h .pad ∧ r = h (.path .third) ∧ q = h (.path .second) ∧ p = h (.path .first) := by
  constructor
  · intro eq
    rw [← eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    funext a
    cases a with
    | path j | right j | helper j => cases j <;> rfl
    | triangle j _ => cases j <;> rfl
    | pad => rfl

private theorem selectBit (x : Bool) (k : Nat) :
    (sumBit fun y => if y = x then k else 0) = k := by
  cases x <;> simp [sumBit]

private noncomputable local instance armDecEq (d : Printer) : DecidableEq (Arm d) :=
  Classical.typeDecidableEq _

private theorem selectArm (d : Printer) (x : Arm d) (k : Nat) :
    (sumArm d fun y => if @Eq (Arm d) y x then k else 0) = k := by
  cases d with
  | bare =>
    obtain ⟨r,z,f⟩ := x
    cases r <;> cases z <;> simp [sumArm, sumBit, Arm.mk.injEq, funext_iff]
  | decorated =>
    obtain ⟨r,z,f⟩ := x
    cases ht : f rfl <;> cases r <;> cases z <;> simp [sumArm, sumBit, Arm.mk.injEq, funext_iff, ht]
private theorem selectAnd (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)]
    (k : Nat) : (if p ∧ q then k else 0) = (if p then if q then k else 0 else 0) := by
  by_cases hp : p <;> simp [hp]

/-- A prescribed function on the actual private names occurs exactly once. -/
theorem sectionMultiplicity (d : Printer) (h : Aux d → Bool) :
    ((sections d).map (fun w => @ite Nat (w = h) (Classical.propDecidable _) 1 0)).sum = 1 := by
  classical
  simp only [sections, bitBranches_sum, armBranches_sum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, section_eq, selectAnd, selectArm, selectBit]


private noncomputable def indicator (x y : α) : Nat :=
  @ite Nat (x = y) (Classical.propDecidable _) 1 0

private theorem indicator_weight (indices : List ι) (h : ι → α) (v : List α) :
    IndependentBlockSum.weight (fun i y => indicator y (h i)) indices v =
      indicator v (indices.map h) := by
  classical
  induction indices generalizing v with
  | nil => cases v <;> simp [indicator, IndependentBlockSum.weight]
  | cons i rest ih =>
    cases v with
    | nil => simp [indicator, IndependentBlockSum.weight]
    | cons y ys =>
      simp only [IndependentBlockSum.weight, ih, List.map_cons]
      by_cases hy : y = h i <;> by_cases hys : ys = rest.map h <;>
        simp [indicator, IndependentBlockSum.weight, ih, hy, hys]

private theorem readTuple_of_map (h : Completion s d) :
    readTuple ((List.finRange s).map h) = h := by
  funext i
  simp [readTuple, List.getElem?_eq_getElem (show i.val < ((List.finRange s).map h).length by simp)]

/-- Every named global completion is read exactly once by the tuple enumeration. -/
theorem completionMultiplicity (d : Printer) (h : Completion s d) :
    ((IndependentBlockSum.tuples (fun _ => sections d) (List.finRange s)).map
      (fun v => @ite Nat (readTuple v = h) (Classical.propDecidable _) 1 0)).sum = 1 := by
  classical
  let ids := List.finRange s
  let choices := fun (_ : Fin s) => sections d
  have equal : (IndependentBlockSum.tuples choices ids).map (fun v => indicator (readTuple v) h) =
      (IndependentBlockSum.tuples choices ids).map
        (IndependentBlockSum.weight (fun i y => indicator y (h i)) ids) := by
    apply List.map_congr_left
    intro v hv
    rw [indicator_weight]
    have hl : v.length = s := by simpa [ids] using tuple_length choices ids v hv
    have same : readTuple v = h ↔ v = ids.map h := by
      constructor
      · intro H
        rw [← H]
        exact (readTuple_map v hl).symm
      · rintro rfl
        exact readTuple_of_map h
    simp [indicator, same]
  change ((IndependentBlockSum.tuples choices ids).map (fun v => indicator (readTuple v) h)).sum = 1
  rw [equal, IndependentBlockSum.sumProduct]
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.map_cons, IndependentBlockSum.product]
    change ((sections d).map (fun y => indicator y (h i))).sum * _ = 1
    rw [show ((sections d).map (fun y => indicator y (h i))).sum = 1 from sectionMultiplicity d (h i)]
    simpa only [Nat.one_mul] using ih

/-- Evaluate a completed physical word on the printer's positive-integer addresses. -/
def numberedWord (x : Fin q → Bool) (root : Bool) (h : Completion s d) (v : Nat) : Bool :=
  match decode q s d v with
  | some n => extend x root h n
  | none => false

private theorem weight_rename (a b : Nat) (w : β → Bool) (f : α → β) (cs : List (Row α)) :
    rowsWeight a b w (cs.map (fun c => c.rename f)) = rowsWeight a b (fun v => w (f v)) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, rowsWeight, ih]
    rfl

theorem numberedPartition (a b : Nat) (d : Printer) (F : Fin s → Row (Fin q))
    (x : Fin q → Bool) (root : Bool) :
    ((IndependentBlockSum.tuples (fun _ => sections d) (List.finRange s)).map (fun v =>
      rowsWeight a b (numberedWord (s := s) x root (readTuple v)) (numbered d F))).sum =
    IndependentBlockSum.product ((List.finRange s).map fun i => 2 * H a b d (trueCount (F i) x)) := by
  simpa only [numbered, weight_rename, numberedWord, decode_number] using
    printedPartition a b d F x root

end FiveRow.Thermal
#print axioms FiveRow.Thermal.printedPartition
#print axioms FiveRow.Thermal.completionMultiplicity
#print axioms FiveRow.Thermal.numberedPartition
