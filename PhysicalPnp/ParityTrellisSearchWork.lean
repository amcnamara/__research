import PhysicalPnp.ParityTrellisSearchBudget

/-! Work inside an attempted transition. A stored-plan query counts plan
nodes visited and materialized XOR bits. The association-list bank scans all
viable candidates for each distinct key. These counts separate table work
from the number of transitions. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityMinimum (Bits)
open ParityCutRank (Space)
open ParityBasis (Plan)

structure CheckReport where
  accepts : Bool
  visits : ℕ
  xorBits : ℕ

def measuredCheck : (P : Plan t k) → Bits k → CheckReport
  | .done, _ => ⟨true,1,0⟩
  | .check rest, y =>
    if y 0 then ⟨false,1,0⟩ else
      let next := measuredCheck rest (Fin.tail y)
      ⟨next.accepts,next.visits+1,next.xorBits⟩
  | .pivot _ _ m rest, y =>
    let head := y 0
    let tail := Vector.ofFn (fun i=>y i.succ ^^ (m[i.val] && head))
    let next := measuredCheck rest (fun i=>tail[i.val])
    ⟨next.accepts,next.visits+1,next.xorBits+m.toArray.size⟩

private theorem triangle_next (k : ℕ) : k*(k-1)+2*k=(k+1)*(k+1-1) := by
  cases k with
  | zero => rfl
  | succ k => simp; ring

theorem plan_query (P : Plan t k) (y : Bits k) :
    let q := measuredCheck P y
    q.accepts=zeroCheck P y ∧ q.visits≤k+1 ∧ 2*q.xorBits≤k*(k-1) := by
  induction P with
  | done => exact ⟨rfl,Nat.le_refl 1,Nat.le_refl 0⟩
  | @check k rest ih =>
    obtain ⟨accept,visits,bits⟩ := ih (Fin.tail y)
    cases h : y 0
    · simp only [measuredCheck,zeroCheck,h,Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and]
      exact ⟨accept,by omega,bits.trans ((Nat.le_add_right _ _).trans_eq (triangle_next k))⟩
    · simp [measuredCheck,zeroCheck,h]
  | @pivot k _ _ m rest ih =>
    obtain ⟨accept,visits,bits⟩ := ih (ParityBasis.residual m y)
    refine ⟨accept,Nat.succ_le_succ visits,?_⟩
    change 2*((measuredCheck rest (ParityBasis.residual m y)).xorBits+m.toArray.size)≤_
    rw [Vector.size_toArray,Nat.mul_add,←triangle_next]
    omega

/-- One scan through the entire candidate list for each key passed to `pick`. -/
def keyScanEntries (rows : List (Entry t k)) : ℕ :=
  ((rows.map Entry.key).dedup.map (fun _=>rows.length)).sum

theorem key_scan (rows : List (Entry t k)) : keyScanEntries rows≤rows.length^2 := by
  have h := (List.dedup_sublist (rows.map Entry.key)).length_le
  rw [List.length_map] at h
  simpa [keyScanEntries,pow_two] using Nat.mul_le_mul_right rows.length h

/-- Charge the full tail examined by each possible membership scan of `dedup`.
Membership may succeed earlier. The measured procedure reuses the deduplicated tail. -/
def distinctReport [DecidableEq α] : List α → List α × ℕ
  | [] => ([],0)
  | a::xs =>
    let rest := distinctReport xs
    (if a ∈ rest.1 then rest.1 else a::rest.1, rest.2+rest.1.length)

theorem distinct_work [DecidableEq α] (xs : List α) :
    (distinctReport xs).1=xs.dedup ∧ 2*(distinctReport xs).2≤xs.length*(xs.length-1) := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons x xs ih =>
    obtain ⟨values,work⟩ := ih
    constructor
    · simp only [distinctReport,values,List.mem_dedup]
      by_cases mem : x ∈ xs <;> simp [mem]
    · change 2*((distinctReport xs).2+(distinctReport xs).1.length)≤(xs.length+1)*(xs.length+1-1)
      rw [values,Nat.mul_add,←triangle_next]
      have short := (List.dedup_sublist xs).length_le
      omega

/-- The list that `argmin` receives after the full key scan for each bucket. -/
def priceEntries (rows : List (Entry t k)) : ℕ :=
  ((rows.map Entry.key).dedup.map (fun s=>(rows.filter (fun q=>decide (q.key=s))).length)).sum

theorem price_scan (rows : List (Entry t k)) : priceEntries rows≤keyScanEntries rows := by
  let keys := (rows.map Entry.key).dedup
  change (keys.map _).sum≤(keys.map _).sum
  induction keys with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

/-- Scalar comparisons can read up to k syndrome bits (or two natural prices).
This ledger bounds the number of compared records, before that bit cost. -/
def mergeWork (rows : List (Entry t k)) :=
  (distinctReport (rows.map Entry.key)).2+keyScanEntries rows+priceEntries rows

theorem merge_work (rows : List (Entry t k)) : mergeWork rows≤3*rows.length^2 := by
  have a := (distinct_work (rows.map Entry.key)).2
  simp only [List.length_map] at a
  have left : rows.length*(rows.length-1)≤rows.length^2 := by
    rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have b := key_scan rows
  have c := price_scan rows
  unfold mergeWork
  omega

@[simp] theorem options_length (i : Fin t) (v : Space k) (w : ℕ) (rows : List (Entry t k)) :
    (options i v w rows).length=2*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change (r::take i v w r :: options i v w rs).length=2*(r::rs).length
    simp only [List.length_cons,ih]; omega

theorem merge_bound (i : Fin t) (v : Space k) (w : ℕ) (rows : List (Entry t k))
    (canFinish : Entry t k→Bool) :
    mergeWork ((options i v w rows).filter canFinish) ≤ 3*(2*rows.length)^2 := by
  apply (merge_work _).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by simpa using List.length_filter_le canFinish (options i v w rows)) _

/-- Comparisons charged for merging at one actual cut. The bank and branch
predicate are the inputs of `advance` at that position. -/
def comparisonsAt (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (d : Fin t) :=
  let rows := (report C w y d.val).rows
  let plan := (ParityBasis.rankReport C (after t (d.val+1))).plan
  let choices := options d (ParityCutRank.word k (C d)) (w d) rows
  mergeWork (choices.filter (fun r=>allowed plan (ParityCutRank.word k y-r.key)))

theorem comparison_budget (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) :
    (∑d : Fin t,comparisonsAt C w y d) ≤ ∑d : Fin t,3*(2*liveSize C y d.val)^2 := by
  apply Finset.sum_le_sum
  intro d _
  unfold comparisonsAt
  apply (merge_bound d _ (w d) _ _).trans_eq
  rw [layer_card C w y d.val d.isLt.le]
  rfl

theorem entry_storage (r : Entry t k) : r.buffer.toArray.size=k ∧ r.used.card≤t :=
  ⟨r.buffer.size_toArray,by simpa using r.used.card_le_univ⟩

end PhysicalPnp.ParityTrellisSearch
