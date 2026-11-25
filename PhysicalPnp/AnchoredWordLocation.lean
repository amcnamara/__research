import PhysicalPnp.AnchoredWordWitness

/-! A reading near a zero still selects a reachable cell. Backtracking
from it recovers a witness with polynomial spatial resolution whenever
the dictionary has polynomially many entries. -/
namespace PhysicalPnp.AnchoredWord.Location

open Set

noncomputable def index (m : ℕ) (pos : 0 < m) (y : ℝ) : Fin m :=
  ⟨min ⌊(m:ℝ)*y⌋₊ (m-1), by have := min_le_right ⌊(m:ℝ)*y⌋₊ (m-1); omega⟩

theorem coordinate (m : ℕ) (pos : 0 < m) (y : ℝ) (unit : y ∈ Icc (0:ℝ) 1) :
    (m:ℝ)*y ∈ Icc ((index m pos y).val : ℝ) ((index m pos y).val+1) := by
  have nonneg : 0 ≤ (m:ℝ)*y := mul_nonneg (Nat.cast_nonneg m) unit.1
  have top : (m:ℝ)*y ≤ m := by simpa using mul_le_mul_of_nonneg_left unit.2 (Nat.cast_nonneg m)
  have floorLo := Nat.floor_le nonneg
  have floorHi := Nat.lt_floor_add_one ((m:ℝ)*y)
  constructor
  · exact (Nat.cast_le.mpr (min_le_left ⌊(m:ℝ)*y⌋₊ (m-1))).trans floorLo
  · by_cases h : ⌊(m:ℝ)*y⌋₊ ≤ m-1
    · simpa [index, Nat.min_eq_left h] using floorHi.le
    · simpa [index, Nat.min_eq_right (Nat.le_of_not_ge h), Nat.cast_sub pos, Nat.cast_one] using top

theorem live (rs : List Ban) (n : ℕ) (x y : ℝ) (unit : y ∈ Icc (0:ℝ) 1)
    (root : |field rs n x| ≤ 1)
    (precision : |y-x| ≤ 1/(16*((states rs).length:ℝ))) :
    (flags rs n).get (index _ (by simp [states]) y) = true := by
  let d := (states rs).length
  have pos : 0 < d := by simp [d,states]
  have p : 0 < (d:ℝ) := by exact_mod_cast pos
  have moved : |(d:ℝ)*y - d*x| ≤ 1/16 := by
    rw [←mul_sub, abs_mul, abs_of_pos p]
    calc (d:ℝ)*|y-x| ≤ d*(1/(16*d)) := mul_le_mul_of_nonneg_left precision p.le
         _ = 1/16 := by field_simp; ring
  have low := (abs_le.mp root).2
  change 2 * RobustWitness.Mesh.curve (flags rs n) ((d:ℝ)*x) ≤ 1 at low
  have shift := (abs_le.mp (RobustWitness.Mesh.error (flags rs n) ((d:ℝ)*y) ((d:ℝ)*x))).2
  have here := RobustWitness.Mesh.on_cell (flags rs n) (index d pos y) (coordinate d pos y unit)
  cases bit : (flags rs n).get (index d pos y)
  · have blank : RobustWitness.Mesh.curve (flags rs n) ((d:ℝ)*y) = 1 := by simpa only [bit, if_false, Bool.false_eq_true] using here
    exfalso
    linarith only [low, shift, blank, moved]
  · rfl

/-- The precision is required only on the measured position. The
perturbation itself may be an arbitrary continuous physical error. -/
theorem witness (rs : List Ban) (n : ℕ) (x y : ℝ) (g : ℝ → ℝ)
    (unit : y ∈ Icc (0:ℝ) 1) (zero : g x = 0) (noise : |g x-field rs n x| ≤ 1)
    (precision : |y-x| ≤ 1/(16*((states rs).length:ℝ))) :
    let i := index (states rs).length (by simp [states]) y
    ∃ w, Witness.back rs n ((states rs).get i) = some w ∧ w.length = n ∧ Valid rs w := by
  have signal : |field rs n x| ≤ 1 := by simpa [zero] using noise
  obtain ⟨w,got,len,good,_⟩ := Witness.recover rs n _ ((flag_at ..).mp (live rs n x y unit signal precision))
  exact ⟨w,got,len,good⟩

/-- Executable cell lookup for a rational sensor reading. -/
def bin (m : ℕ) (pos : 0 < m) (num den : ℕ) : Fin m :=
  ⟨min (m*num/den) (m-1), by have := min_le_right (m*num/den) (m-1); omega⟩

theorem rational (m : ℕ) (pos : 0 < m) (num den : ℕ) :
    index m pos ((num:ℝ)/den) = bin m pos num den := by
  apply Fin.ext
  simp only [index, bin, ←mul_div_assoc, ←Nat.cast_mul, Nat.floor_div_eq_div]

/-- A reading can suggest a witness only at an independently reachable
state. This check also covers out-of-range or faulty sensor inputs. -/
def candidate (rs : List Ban) (n num den : ℕ) : Option (List Bool) :=
  let i := bin (states rs).length (by simp [states]) num den
  if (flags rs n).get i then Witness.back rs n ((states rs).get i) else none

theorem certified (rs : List Ban) (n num den : ℕ) (v : List Bool)
    (got : candidate rs n num den = some v) : v.length = n ∧ Valid rs v := by
  unfold candidate at got
  dsimp only at got
  split at got
  next yes =>
    obtain ⟨w,h,len,ok,_⟩ := Witness.recover rs n _ ((flag_at ..).mp yes)
    obtain rfl := Option.some.inj (h.symm.trans got)
    exact ⟨len,ok⟩
  next no => contradiction

theorem observed (rs : List Ban) (n num den : ℕ) (nonzero : 0 < den) (bounded : num ≤ den)
    (x : ℝ) (g : ℝ → ℝ) (zero : g x = 0) (noise : |g x - field rs n x| ≤ 1)
    (precision : |(num:ℝ)/den-x| ≤ 1/(16*((states rs).length:ℝ))) :
    ∃ v, candidate rs n num den = some v ∧ v.length = n ∧ Valid rs v := by
  have unit : (num:ℝ)/den ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by exact_mod_cast nonzero)).mpr (by exact_mod_cast bounded)⟩
  have yes := live rs n x _ unit (by simpa [zero] using noise) precision
  rw [rational] at yes
  obtain ⟨w,got,len,ok,_⟩ := Witness.recover rs n _ ((flag_at ..).mp yes)
  exact ⟨w,by simp only [candidate,yes,if_true]; exact got,len,ok⟩

end PhysicalPnp.AnchoredWord.Location
