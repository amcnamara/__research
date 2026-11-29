import OppositeBankVerifier

/-! A checked table for the exact two-orientation price of each mismatch histogram. -/
namespace OppositeBankVerifier
open FiveRow
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

/-- A maximizing pair i ≤ j is encoded as 16*i+j at each attainable mismatch count.
Unattainable entries are immaterial. finite_prices checks every lookup used below. -/
def representative : Array Nat := #[
  15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 47, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 63, 0, 0,
  0, 0, 0, 0, 45, 0, 62, 0, 0, 0, 0, 0, 79, 0, 0, 61,
  0, 0, 0, 78, 0, 0, 0, 0, 60, 0, 77, 95, 0, 0, 0, 0,
  94, 76, 0, 0, 0, 93, 0, 0, 75, 0, 111, 0, 0, 110, 0, 91,
  109, 0, 0, 108, 90, 0, 107, 0, 0, 127, 126, 125, 124, 123, 122, 121,
  120, 136, 137, 138, 139, 153, 141, 142, 154, 0, 0, 155, 0, 170, 156, 0,
  0, 157, 171, 0, 158, 0, 0, 172, 0, 187, 0, 0, 173, 0, 0, 0,
  188, 174, 0, 0, 0, 0, 175, 189, 0, 204, 0, 0, 0, 0, 190, 0,
  0, 0, 205, 0, 0, 191, 0, 0, 0, 0, 0, 206, 0, 221, 0, 0,
  0, 0, 0, 0, 207, 0, 0, 0, 222, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 223, 0, 238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 239, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 255]

def repI (c : Nat) := representative.getD c 0 / 16
def repJ (c : Nat) := representative.getD c 0 % 16
def price (c : Nat) := min (repI c) (repJ c)

theorem finite_prices : ∀ i j : Fin 16, let c := count i.val j.val
    repI c ≤ 15 ∧ repJ c ≤ 15 ∧ count (repI c) (repJ c) = c ∧
    min i.val j.val ≤ price c ∧ 137*price c ≤ 11*c ∧
    11*c ≤ 137*price c + 420 ∧ (price c ≤ 5 → c ≤ 100) := by decide

theorem at_hundred : price 100 = 5 ∧ price 88 = 4 ∧ price 225 = 15 ∧
    (∀ i j : Fin 16, count i.val j.val = 100 →
      (i.val = 5 ∧ j.val = 10) ∨ (i.val = 10 ∧ j.val = 5)) := by decide

theorem requested_odd : ∀ neg pivot a b : Bool,
    (((pivot ^^ neg) ^^ a) ^^ b) = true ↔ pivot = (neg ^^ (a == b)) := by decide

private theorem per_star (s : Star n) (x : Fin n → Bool) :
    localScore s x + localScore s (flip x) ≤ price (comparisons s x) ∧
    137*price (comparisons s x) ≤ 11*comparisons s x ∧
    11*comparisons s x ≤ 137*price (comparisons s x)+420 ∧ price (comparisons s x) ≤ 15 := by
  have hp : equals x s.positive ≤ 15 := by
    rw [← s.positive_size]; exact List.countP_le_length
  have hn : equals x s.negative ≤ 15 := by
    rw [← s.negative_size]; exact List.countP_le_length
  have h := finite_prices ⟨equals x s.positive, by omega⟩ ⟨equals x s.negative, by omega⟩
  dsimp only at h
  rw [comparisons_formula]
  obtain ⟨hi, _, _, cost, low, high, _⟩ := h
  exact ⟨Nat.le_trans (local_both s x) cost, low, high, Nat.le_trans (Nat.min_le_left _ _) hi⟩

def betterWord (ss : Fin P → Star n) (x : Fin n → Bool) :=
  if loss (word ss x) (source ss) ≤ loss (word ss (flip x)) (source ss)
    then word ss x else word ss (flip x)

theorem better_loss (ss : Fin P → Star n) (x : Fin n → Bool) :
    loss (betterWord ss x) (source ss) =
      min (total (fun p => localScore (ss p) x)) (total (fun p => localScore (ss p) (flip x))) := by
  unfold betterWord
  split <;> rename_i h <;> rw [original_score] <;> simp only [original_score] at h <;> omega

def allComparisons (ss : Fin P → Star n) (x : Fin n → Bool) :=
  total (fun p => comparisons (ss p) x)

def priceSum (ss : Fin P → Star n) (x : Fin n → Bool) :=
  total (fun p => price (comparisons (ss p) x))

def otherCounts (ss : Fin P → Star n) (x : Fin n → Bool) :=
  total (fun p => if comparisons (ss p) x = 100 then 0 else 1)

private theorem list_prices (ss : Fin P → Star n) (x : Fin n → Bool) (ps : List (Fin P)) :
    let c := fun p => comparisons (ss p) x
    let b := fun p => price (c p)
    (ps.map (fun p => localScore (ss p) x)).sum + (ps.map (fun p => localScore (ss p) (flip x))).sum
      ≤ (ps.map b).sum ∧
    137*(ps.map b).sum ≤ 11*(ps.map c).sum ∧
    11*(ps.map c).sum ≤ 137*(ps.map b).sum + 420*ps.length ∧
    (ps.map b).sum ≤ 5*ps.length + 10*(ps.map (fun p => if c p = 100 then 0 else 1)).sum := by
  dsimp only
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h1,h2,h3,h4⟩ := per_star (ss p) x
    obtain ⟨a,b,c,d⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    by_cases e : comparisons (ss p) x = 100
    · simp only [e, at_hundred.1, if_pos rfl] at *
      omega
    · simp only [e, if_false] at *
      omega

/-- The selected true raw word, the global disagreement bound, the inverse supporting
line and the cost of corrupting 100-count bins are all certified simultaneously. -/
theorem histogram_certificate (ss : Fin P → Star n) (x : Fin n → Bool) :
    2*loss (betterWord ss x) (source ss) ≤ priceSum ss x ∧
    137*priceSum ss x ≤ 11*allComparisons ss x ∧
    11*allComparisons ss x ≤ 137*priceSum ss x + 420*P ∧
    priceSum ss x ≤ 5*P+10*otherCounts ss x := by
  have h := list_prices ss x (List.finRange P)
  simp only [List.length_finRange] at h
  rw [better_loss]
  simp only [total,priceSum,allComparisons,otherCounts]
  omega

def marks (ss : Fin P → Star n) (x : Fin n → Bool)
    (address : Fin P → Fin 15 × Fin 15) : Nat := total fun p =>
  let pos := (ss p).positive.get ⟨(address p).1.val, by rw [(ss p).positive_size]; exact (address p).1.isLt⟩
  let neg := (ss p).negative.get ⟨(address p).2.val, by rw [(ss p).negative_size]; exact (address p).2.isLt⟩
  if request false x pos != request true x neg then 1 else 0

theorem mark_pass (ss : Fin P → Star n) (x : Fin n → Bool) (address : Fin P → Fin 15 × Fin 15)
    (approximation : 200*allComparisons ss x ≤ 45000*marks ss x address+225*P)
    (strict : 1100*marks ss x address < 337*P) :
    32*loss (betterWord ss x) (source ss) < 90*P := by
  have h := histogram_certificate ss x
  omega

theorem most_hundreds_pass (ss : Fin P → Star n) (x : Fin n → Bool)
    (sparse : 16*otherCounts ss x < P) :
    32*loss (betterWord ss x) (source ss) < 90*P := by
  have h := histogram_certificate ss x
  omega

theorem numbered_histogram (printer : Printer) (ss : Fin P → Star n)
    (x : Fin n → Bool) (root : Bool) :
    let cs := source ss
    let w := FiveRow.optimalWord printer cs.get (betterWord ss x) root
    FiveRow.fixed w (betterWord ss x) root ∧
      FiveRow.loss w (FiveRow.numbered printer cs.get) = loss (betterWord ss x) cs ∧
      2*FiveRow.loss w (FiveRow.numbered printer cs.get) ≤ priceSum ss x := by
  let cs := source ss
  have roster : (List.finRange cs.length).map cs.get = cs := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  have h := (FiveRow.numberedPointwiseMinimum printer cs.get (betterWord ss x) root).2
  simp only [sourceRows, roster] at h
  exact ⟨h.1,h.2,h.2 ▸ (histogram_certificate ss x).1⟩

theorem source_length (ss : Fin P → Star n) : (source ss).length = 30*P := by
  have length (ps : List (Fin P)) : (ps.flatMap (starRows ss)).length = 30*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp [starRows] at ih ⊢
      simp only [(ss p).positive_size, (ss p).negative_size] at *
      omega
  simpa [source] using length (List.finRange P)

theorem numbered_mark_pass (printer : Printer) (ss : Fin P → Star n) (x : Fin n → Bool)
    (address : Fin P → Fin 15 × Fin 15) (root : Bool)
    (approximation : 200*allComparisons ss x ≤ 45000*marks ss x address+225*P)
    (strict : 1100*marks ss x address < 337*P) :
    let cs := source ss
    let w := FiveRow.optimalWord printer cs.get (betterWord ss x) root
    32*FiveRow.loss w (FiveRow.numbered printer cs.get) < 3*cs.length := by
  have h := (numbered_histogram printer ss x root).2.1
  have p := mark_pass ss x address approximation strict
  dsimp only
  rw [h, source_length]
  omega

end OppositeBankVerifier

#print axioms OppositeBankVerifier.finite_prices
#print axioms OppositeBankVerifier.histogram_certificate
#print axioms OppositeBankVerifier.mark_pass
#print axioms OppositeBankVerifier.numbered_histogram
#print axioms OppositeBankVerifier.numbered_mark_pass

