import PhysicalPnp.HistoryBoundaryCodeNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# A Plotkin bound for robust increasing readout

An on-coordinate distinguishes a state from every state where that coordinate
is off. Summing over coordinates gives the exact total directed separation.
A balanced coordinate makes the largest possible contribution. This is the
binary double-counting argument of M. Plotkin, applied to the directed distance
required by increasing readout.
[Binary codes with specified minimum distance](https://doi.org/10.1109/TIT.1960.1057584)
-/

namespace PhysicalPnp.HistoryBoundaryCodeFraction

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (directed Distance Universal)
open scoped BigOperators

variable {S : Type} [Fintype S] {b : ℕ}

def onCount (code : S → Cells b) (p : Fin b) : ℕ :=
  (Finset.univ.filter (fun i => p ∈ code i)).card

def total (code : S → Cells b) : ℕ := ∑ i, ∑ j, directed (code i) (code j)

private def contribution (code : S → Cells b) (p : Fin b) (i j : S) : ℕ :=
  if p ∈ code i ∧ p ∉ code j then 1 else 0

omit [Fintype S] in
private theorem pair_sum (code : S → Cells b) (i j : S) :
    directed (code i) (code j) = ∑ p, contribution code p i j := by
  simp only [directed, contribution, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext p
  simp

private theorem column (code : S → Cells b) (p : Fin b) :
    (∑ i, ∑ j, contribution code p i j) = onCount code p * (Fintype.card S - onCount code p) := by
  classical
  let off := (Finset.univ.filter (fun i => p ∉ code i)).card
  have row (i : S) : (∑ j, contribution code p i j) = if p ∈ code i then off else 0 := by
    by_cases hi : p ∈ code i
    · simp only [contribution, hi, true_and, if_true, Finset.sum_boole, Nat.cast_id, off]
    · simp [contribution, hi]
  have others : (Finset.univ.filter (fun i => p ∉ code i)) =
      (Finset.univ.filter (fun i => p ∈ code i))ᶜ := by ext i; simp
  have complement : off = Fintype.card S - onCount code p :=
    (congrArg Finset.card others).trans (Finset.card_compl _)
  simp_rw [row]
  simp [Finset.sum_ite, onCount, complement]

/-- Each coordinate on in exactly a states contributes a·(q−a) ordered pairs. -/
theorem total_eq (code : S → Cells b) :
    total code = ∑ p, onCount code p * (Fintype.card S - onCount code p) := by
  unfold total
  simp_rw [pair_sum code]
  calc
    _ = ∑ i, ∑ p, ∑ j, contribution code p i j := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ p, ∑ i, ∑ j, contribution code p i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun p _ => column code p)

theorem balanced (a q : ℕ) (h : a ≤ q) : a * (q-a) ≤ q^2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  zify [h]
  nlinarith only [sq_nonneg ((a : ℤ) - ((q : ℤ) - a))]

theorem total_upper (code : S → Cells b) : total code ≤ b * (Fintype.card S ^ 2 / 4) := by
  rw [total_eq]
  calc
    _ ≤ ∑ _p : Fin b, Fintype.card S ^ 2 / 4 :=
      Finset.sum_le_sum (fun p _ => balanced (onCount code p) _ (Finset.card_le_univ _))
    _ = _ := by simp

/-- Every ordered pair of distinct states consumes at least e+s+1 units of separation. -/
theorem total_lower (code : S → Cells b) {e s : ℕ} (h : Distance code e s) :
    Fintype.card S * (Fintype.card S-1) * (e+s+1) ≤ total code := by
  classical
  let d := e+s+1
  have row (i : S) : (Fintype.card S-1) * d ≤ ∑ j, directed (code i) (code j) := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, d := by simp [Finset.card_erase_of_mem]
      _ ≤ ∑ j ∈ Finset.univ.erase i, directed (code i) (code j) :=
        Finset.sum_le_sum (fun j hj => h i j (Finset.ne_of_mem_erase hj).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
  calc
    _ = ∑ _i : S, (Fintype.card S-1) * d := by simp [d, Nat.mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => row i)

/-- The directed Plotkin bound, including an empty logical alphabet. -/
theorem plotkin (code : S → Cells b) {e s : ℕ} (h : Distance code e s) :
    4 * (Fintype.card S - 1) * (e+s+1) ≤ Fintype.card S * b := by
  let q := Fintype.card S
  let d := e+s+1
  change 4*(q-1)*d ≤ q*b
  by_cases empty : q=0
  · simp [empty]
  have bounds : q*(q-1)*d ≤ b*(q^2/4) := (total_lower code h).trans (total_upper code)
  apply Nat.le_of_mul_le_mul_left (c := q) _ (Nat.pos_of_ne_zero empty)
  calc
    q * (4*(q-1)*d) = (q*(q-1)*d)*4 := by ring
    _ ≤ (b*(q^2/4))*4 := Nat.mul_le_mul_right 4 bounds
    _ = b*((q^2/4)*4) := Nat.mul_assoc _ _ _
    _ ≤ b*q^2 := Nat.mul_le_mul_left b (Nat.div_mul_le_self _ _)
    _ = q*(q*b) := by ring

/-- Above the relative-distance threshold the bound can be solved for the alphabet size. -/
theorem above_threshold (code : S → Cells b) {e s : ℕ} (h : Distance code e s)
    (large : b < 4*(e+s+1)) :
    Fintype.card S ≤ 4*(e+s+1) / (4*(e+s+1) - b) := by
  let q := Fintype.card S
  let d := e+s+1
  change b < 4*d at large
  change q ≤ 4*d / (4*d-b)
  by_cases empty : q=0
  · simp [empty]
  have one : 1 ≤ q := Nat.pos_of_ne_zero empty
  have raw : 4*(q-1)*d ≤ q*b := plotkin code h
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt large)).mpr
  zify [one, large.le] at raw ⊢
  nlinarith only [raw]

/-- At or above a quarter of the cell width in errors, the number of logical
states grows at most linearly in the width. -/
theorem quarter_width (code : S → Cells b) {e s : ℕ} (h : Distance code e s)
    (quarter : b ≤ 4*(e+s)) : Fintype.card S ≤ b/4 + 1 := by
  let q := Fintype.card S
  let d := e+s+1
  change q ≤ b/4+1
  by_cases empty : q=0
  · simp [empty]
  have one : 1 ≤ q := Nat.pos_of_ne_zero empty
  have enough : b+4 ≤ 4*d := by dsimp [d]; omega
  have count : (q-1)*(b+4) ≤ q*b := calc
    _ ≤ (q-1)*(4*d) := Nat.mul_le_mul_left _ enough
    _ = 4*(q-1)*d := by ring
    _ ≤ q*b := plotkin code h
  have remaining : (q-1)*4 ≤ b := by
    zify [one] at count ⊢
    nlinarith only [count]
  have limit := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr remaining
  omega

theorem quarter_errors (code : S → Cells b) {e s : ℕ} (h : Distance code e s)
    (quarter : b ≤ 4*(e+s)) : Fintype.card S ≤ e+s+1 :=
  (quarter_width code h quarter).trans (by omega)

/-- Two coordinates for each edge of the complete graph on four vertices.
Each state turns on the coordinates of its incident edges. -/
def four : Fin 4 → Cells 12
  | 0 => {0, 1, 2, 3, 4, 5}
  | 1 => {0, 1, 6, 7, 8, 9}
  | 2 => {2, 3, 6, 7, 10, 11}
  | _ => {4, 5, 8, 9, 10, 11}

theorem four_universal {e s : ℕ} (budget : e+s=3) : Universal four e s := by
  have distance : Distance four 2 1 := by unfold Distance; decide
  apply (HistoryBoundaryCodeNoise.universal_iff four e s).mpr
  intro i j different
  rw [budget]
  exact distance i j different

/-- Four is the exact maximum at twelve coordinates and three errors of any fixed split. -/
theorem twelve_max (code : S → Cells 12) {e s : ℕ} (budget : e+s=3) (h : Universal code e s) :
    Fintype.card S ≤ 4 := by
  exact quarter_width code ((HistoryBoundaryCodeNoise.universal_iff code e s).mp h) (by omega)

end PhysicalPnp.HistoryBoundaryCodeFraction
