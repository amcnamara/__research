import PhysicalPnp.WarmReadout
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! Test a symbolic alternative to thermal sampling: replace local factors by
weighted perfect-matching gadgets with one Boolean terminal per incident edge. -/

namespace PhysicalPnp.MatchingReadout

/-- Deleting terminals from a fixed gadget leaves a perfect matching only for
one parity of the number deleted. This is independent of its edge weights. -/
theorem deleted_parity {V : Type*} [Fintype V] [DecidableEq V] (d : Finset V)
    {G : SimpleGraph {v : V // v ∉ d}} {M : G.Subgraph} (h : M.IsPerfectMatching) :
    d.card % 2 = Fintype.card V % 2 := by
  obtain ⟨k,hk⟩ := h.even_card
  rw [Fintype.card_subtype_compl (fun v => v ∈ d), Fintype.card_coe] at hk
  have le := d.card_le_univ
  omega

def contract {K : Type*} [CommSemiring K] (l : Bool → K) (f : Bool → Bool → K)
    (r : Bool → K) : K := ∑ x, ∑ y, l x * f x y * r y

/-- A choice of two unary probes at each terminal and a common binary middle
signature. All components obey the parity support required of individual matchgates. -/
structure SectorEncoding {K : Type*} [CommSemiring K] (table : Bool → Bool → K) where
  left : Bool → Bool → K
  right : Bool → Bool → K
  middle : Bool → Bool → K
  leftLabel : Bool → Bool
  rightLabel : Bool → Bool
  parity : Bool
  leftSupport : ∀ i x, x ≠ leftLabel i → left i x = 0
  rightSupport : ∀ j y, y ≠ rightLabel j → right j y = 0
  middleSupport : ∀ x y, (x ^^ y) ≠ parity → middle x y = 0
  reproduce : ∀ i j, table i j = contract (left i) middle (right j)

private theorem supported_contract {K : Type*} [CommSemiring K] {l r : Bool → K}
    (f : Bool → Bool → K) {i j : Bool} (hl : ∀ x, x ≠ i → l x = 0)
    (hr : ∀ x, x ≠ j → r x = 0) : contract l f r = l i * f i j * r j := by
  unfold contract
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · intro y _ hy
      rw [hr y hy, mul_zero]
    · simp
  · intro x _ hx
    simp [hl x hx]
  · simp

/-- Four nonzero readings from a single parity sector necessarily have zero determinant. -/
theorem all_nonzero_rank_one {K : Type*} [CommSemiring K] {table : Bool → Bool → K}
    (m : SectorEncoding table) (nz : ∀ i j, table i j ≠ 0) :
    table false false * table true true = table false true * table true false := by
  have point i j := (m.reproduce i j).trans (supported_contract m.middle
    (m.leftSupport i) (m.rightSupport j))
  have parity i j : (m.leftLabel i ^^ m.rightLabel j) = m.parity := by
    by_contra wrong
    apply nz i j
    rw [point, m.middleSupport _ _ wrong, mul_zero, zero_mul]
  have left := Bool.xor_left_inj.mp ((parity false false).trans (parity true false).symm)
  have right := Bool.xor_right_inj.mp ((parity false false).trans (parity false true).symm)
  simp only [point, left, right]
  ring

def pin (z : ℚ) (requested actual : Bool) : ℚ := if requested = actual then 1 else z

def softOr (z : ℚ) (x y : Bool) : ℚ := if x || y then 1 else z

/-- Boltzmann sum of one soft OR and two independently set soft unary pins. -/
def response (z : ℚ) (i j : Bool) := contract (pin z i) (softOr z) (pin z j)

theorem response_positive {z : ℚ} (hz : 0 < z) (i j : Bool) : 0 < response z i j := by
  cases i <;> cases j <;> simp [response, contract, pin, softOr, Fintype.sum_bool] <;> positivity

theorem response_determinant (z : ℚ) :
    response z false false * response z true true - response z false true * response z true false =
      (1-z^2)^2 * (z-1) := by
  simp [response, contract, pin, softOr, Fintype.sum_bool]
  ring

/-- Arbitrarily signed or complex internal weights do not suffice for such a
componentwise encoding. The hidden pin settings can be chosen independently. -/
theorem soft_clause_obstruction (K : Type*) [Field K] [CharZero K] {z : ℚ}
    (hz : 0 < z) (hc : z < 1) : ¬ Nonempty (SectorEncoding (fun i j => (response z i j : K))) := by
  rintro ⟨enc⟩
  have rank := all_nonzero_rank_one enc (fun i j => by exact_mod_cast (response_positive hz i j).ne')
  have eq : response z false false * response z true true = response z false true * response z true false := by
    exact_mod_cast rank
  have nonzero : (1-z^2)^2 * (z-1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by nlinarith [mul_pos hz (sub_pos.mpr hc)])) (sub_ne_zero.mpr hc.ne)
  apply nonzero
  rw [← response_determinant, eq, sub_self]

theorem warm_obstruction (K : Type*) [Field K] [CharZero K] (s : ℕ) :
    ¬ Nonempty (SectorEncoding (fun i j => (response (Warm.parameter (Warm.modulus s)) i j : K))) := by
  obtain ⟨low,high⟩ := Warm.parameter_band s
  exact soft_clause_obstruction K (by linarith) (by linarith)

private theorem response_range {z : ℚ} (hz : 2/5 ≤ z) (hc : z ≤ 1/2) (i j : Bool) :
    1/4 ≤ response z i j ∧ response z i j ≤ 4 := by
  have pos : 0 ≤ z := by linarith
  have sq := pow_le_pow_left₀ pos hc 2
  have cube := pow_le_pow_left₀ pos hc 3
  cases i <;> cases j <;> simp [response, contract, pin, softOr, Fintype.sum_bool] <;>
    constructor <;> nlinarith [sq_nonneg z, pow_nonneg pos 3]

private theorem product_error {a b u v : ℚ} (ha : |a| ≤ 4) (hb : |b| ≤ 4)
    (da : |a-u| ≤ 1/128) (db : |b-v| ≤ 1/128) : |a*b-u*v| ≤ 9/128 := by
  have hu : |u| ≤ 5 := by
    have s := abs_add_le (u-a) a
    rw [sub_add_cancel, abs_sub_comm u a] at s
    linarith
  calc
    _ = |(a-u)*b+u*(b-v)| := by congr 1; ring
    _ ≤ |a-u| * |b| + |u| * |b-v| := by simpa only [abs_mul] using abs_add_le ((a-u)*b) (u*(b-v))
    _ ≤ (1/128)*4+5*(1/128) := add_le_add (mul_le_mul da hb (abs_nonneg _) (by norm_num))
      (mul_le_mul hu db (abs_nonneg _) (by norm_num))
    _ = _ := by norm_num

/-- The same restricted encoding also fails to approximate all four real
partition readings to a constant additive accuracy throughout the warm interval. -/
theorem robust_obstruction (K : Type*) [Field K] [CharZero K] {z : ℚ}
    (hz : 2/5 ≤ z) (hc : z ≤ 1/2) (t : Bool → Bool → ℚ)
    (close : ∀ i j, |response z i j - t i j| ≤ 1/128) :
    ¬ Nonempty (SectorEncoding (fun i j => (t i j : K))) := by
  rintro ⟨enc⟩
  have nz (i j : Bool) : 0 < t i j := by
    have hi := (abs_le.mp (close i j)).2
    linarith [(response_range hz hc i j).1]
  have rank := all_nonzero_rank_one enc (fun i j => by exact_mod_cast (nz i j).ne')
  have same : t false false * t true true = t false true * t true false := by exact_mod_cast rank
  have bounded i j : |response z i j| ≤ 4 := by
    rw [abs_of_pos (response_positive (by linarith) i j)]
    exact (response_range hz hc i j).2
  have p1 := product_error (bounded false false) (bounded true true) (close false false) (close true true)
  have p2 := product_error (bounded false true) (bounded true false) (close false true) (close true false)
  rw [same] at p1
  have zsq := pow_le_pow_left₀ (by linarith : 0 ≤ z) hc 2
  have large : (9/32:ℚ) ≤ (1-z^2)^2*(1-z) := calc
    _ = (3/4:ℚ)^2*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by nlinarith) 2) (by linarith)
      (by norm_num) (sq_nonneg _)
  have det := response_determinant z
  linarith [(abs_le.mp p1).1, (abs_le.mp p2).2]

/-- Allowing a sum of two parity sectors bypasses this support obstruction. -/
def sector {K : Type*} [Zero K] (f : Bool → Bool → K) (p x y : Bool) : K :=
  if (x ^^ y) = p then f x y else 0

theorem two_sectors {K : Type*} [AddZeroClass K] (f : Bool → Bool → K) (x y : Bool) :
    sector f false x y + sector f true x y = f x y := by
  cases x <;> cases y <;> simp [sector]

end PhysicalPnp.MatchingReadout
