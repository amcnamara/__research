import PhysicalPnp.TourSwitchChart

/-! Count actual adjacency observations, including early exits, in three-lane
chart recognition. The separate indexed allowance charges the forward and
inverse address tables even when no matrix entries are read. -/
namespace PhysicalPnp.TourSwitchChart

open TourSwitchParse (Board Matrix)
open TourSwitchThree (Vertex Lane Local)
open GroundReadoutBinarySolver (Meter)

private def allReads (p : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨true,0⟩
  | a::l =>
    let test := p a
    if test.value then
      let rest := allReads p l
      ⟨rest.value,test.steps+rest.steps⟩
    else ⟨false,test.steps⟩

private theorem all_value (p : α→Meter Bool) (l : List α) :
    (allReads p l).value=l.all (fun a=>(p a).value) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases eq:(p a).value <;> simp [allReads,eq,ih]

private theorem all_bound (p : α→Meter Bool) (l : List α) (h : ∀a,(p a).steps≤k) :
    (allReads p l).steps≤k*l.length := by
  induction l with
  | nil => simp [allReads]
  | cons a l ih =>
    have at_ := h a
    cases eq:(p a).value <;> simp [allReads,eq,Nat.mul_succ] <;> omega

private def findReads (p : α→Meter Bool) : List α→Meter (Option α)
  | [] => ⟨none,0⟩
  | a::l =>
    let test := p a
    if test.value then ⟨some a,test.steps⟩ else
      let rest := findReads p l
      ⟨rest.value,test.steps+rest.steps⟩

private theorem find_value (p : α→Meter Bool) (l : List α) :
    (findReads p l).value=l.find? (fun a=>(p a).value) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases eq:(p a).value <;> simp [findReads,eq,ih]

private theorem find_bound (p : α→Meter Bool) (l : List α) (h : ∀a,(p a).steps≤k) :
    (findReads p l).steps≤k*l.length := by
  induction l with
  | nil => simp [findReads]
  | cons a l ih =>
    have at_ := h a
    cases eq:(p a).value <;> simp [findReads,eq,Nat.mul_succ] <;> omega

private def square (n : ℕ) (test : Fin n→Fin n→Bool) : Meter Bool :=
  allReads (fun i=>allReads (fun j=>⟨test i j,1⟩) (List.finRange n)) (List.finRange n)

private theorem square_value (n : ℕ) (test : Fin n→Fin n→Bool) :
    (square n test).value=(List.finRange n).all (fun i=>(List.finRange n).all (test i)) := by
  simp [square,all_value]

private theorem square_reads (n : ℕ) (test : Fin n→Fin n→Bool) : (square n test).steps≤n^2 := by
  unfold square
  have row i := all_bound (fun j : Fin n=>(⟨test i j,1⟩ : Meter Bool)) (List.finRange n) (k:=1) (fun _=>le_rfl)
  simpa [pow_two] using all_bound _ (List.finRange n) (k:=n) (fun i=>by simpa using row i)

private def layer (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) : Meter Local :=
  let hit := findReads (fun p : Local=>square 3 (fun a b=>
    A (e.symm (i,a)) (e.symm (finRotate (m+1) i,b)) == decide (b≠p a))) options
  ⟨hit.value.getD 1,hit.steps⟩

private theorem layer_value (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) :
    (layer A e i).value=missing A e i := by
  simp only [layer,missing,find_value,square_value]
  rfl

private theorem layer_reads (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) :
    (layer A e i).steps≤54 := by
  apply (find_bound _ options (k:=3^2) (fun _=>square_reads ..)).trans
  decide

private def chartReads (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) : Meter (Chart m) :=
  let rows := Vector.ofFn (layer A e)
  ⟨⟨e,fun i=>rows[i.val].value⟩,∑i : Fin (m+1),rows[i.val].steps⟩

private theorem chart_value (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) :
    (chartReads A e).value=candidate A e := by
  apply congrArg (Chart.mk e)
  funext i
  simp [layer_value]

private theorem chart_reads (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) :
    (chartReads A e).steps≤54*(m+1) := by
  unfold chartReads
  simp only [Vector.getElem_ofFn,Fin.eta]
  calc
    _ ≤ ∑ _ : Fin (m+1), 54 := Finset.sum_le_sum (fun i _=>layer_reads A e i)
    _ = _ := by simp [mul_comm]

/-- The cost field counts individual raw Boolean adjacency observations. -/
def readReport (m : ℕ) (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    Meter (Option (Chart m)) :=
  match labeling B r with
  | none => ⟨none,0⟩
  | some e =>
    let local_ := chartReads A e
    let c := local_.value
    let checked_ := square (Size m) (fun i j=>A i j == TourSwitchThree.edge c.forbidden (c.labels i) (c.labels j))
    ⟨if checked_.value then some c else none,local_.steps+checked_.steps⟩

theorem read_value (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    (readReport m B A r).value=discover m B A r := by
  cases h : labeling B r <;> simp [readReport,discover,h,square_value,chart_value,verify]

theorem read_bound (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    (readReport m B A r).steps≤54*(m+1)+(Size m)^2 := by
  cases h : labeling B r with
  | none => simp [readReport,h]
  | some e =>
    simp only [readReport,h]
    exact Nat.add_le_add (chart_reads A e) (square_reads ..)

/-- Each output cell of the forward address table makes exactly this many
successive calls in its two uses of `advance`. -/
def forwardTicks (m : ℕ) : ℕ :=
  ∑i : Raw m, (((number m).symm i).1.val+((number m).symm i).2.val)

theorem forward_bound (m : ℕ) : forwardTicks m≤Size m*(m+2) := by
  unfold forwardTicks
  calc
    _ ≤ ∑ _ : Raw m, (m+2) := Finset.sum_le_sum (fun i _=>by
      have layer := ((number m).symm i).1.isLt
      have lane := ((number m).symm i).2.isLt
      omega)
    _ = _ := by simp

/-- Indexed operations permit finite-word arithmetic (including quotient and
remainder), a vector read/write, or a list or pair operation per unit.
The table allowance covers at most N(m+2) permutation calls, N inverse
searches of length N, two inverse checks per site, and constructing the index
lists. Each permutation call on a parsed board uses its explicit port arrays.
The read allowance includes table lookups, tests, and fixed-size lane actions. -/
def metered (m : ℕ) (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    Meter (Option (Chart m)) :=
  let test := readReport m B A r
  ⟨test.value,120*((Size m)+1)^2+96*test.steps⟩

theorem metered_value (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    (metered m B A r).value=discover m B A r := read_value B A r

theorem metered_bound (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) :
    (metered m B A r).steps≤1600*((Size m)+1)^2 := by
  have h := read_bound B A r
  unfold metered
  dsimp only
  unfold Size at *
  nlinarith [Nat.zero_le (m^2)]

end PhysicalPnp.TourSwitchChart
