import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Binary lengths of polynomial multiples of an exponential. The explicit
threshold below works at every larger index and for every smaller raw cutoff. -/
namespace PhysicalPnp.FixedSearch.DotRadiusGrowth

private theorem cube_le_pow (q : ℕ) (large : 10≤q) : q^3 ≤ 2^q := by
  induction q, large using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      _ ≤ (10+d)^3*2 := by ring_nf; omega
      _ ≤ 2^(10+d)*2 := Nat.mul_le_mul_right 2 ih
      _ = _ := (pow_succ _ _).symm

/-- The polynomial overhead fits in an extra floor(j/(a+1)) bits past this
threshold. -/
def threshold (C a : ℕ) := (a+1)*max 10 (4*C*(a+1)^2+2)

theorem size_bound (C a j : ℕ) (large : threshold C a ≤ j) :
    (C*(j+1)^2*2^j+1).size ≤ j+j/(a+1) := by
  let c := a+1
  let q := j/c
  have hc : 0<c := Nat.succ_pos _
  have enough : max 10 (4*C*c^2+2) ≤ q :=
    (Nat.le_div_iff_mul_le hc).mpr (by simpa [threshold,c,mul_comm] using large)
  have ten : 10 ≤ q := (le_max_left _ _).trans enough
  have room : 4*C*c^2+2 ≤ q := (le_max_right _ _).trans enough
  have digit : j+1 ≤ c*(q+1) := by
    have mod := Nat.mod_lt j hc
    have expand := Nat.mod_add_div j c
    change j%c+c*q=j at expand
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have mag : C*(j+1)^2 ≤ (4*C*c^2)*q^2 := by
    calc
      _ ≤ C*(c*(q+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left digit _)
      _ ≤ C*(c*(2*q))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left c (by omega : q+1≤2*q)) _)
      _ = _ := by ring
  have enoughBits : C*(j+1)^2+1 < 2^q := by
    have pos : 0<q^2 := pow_pos (by omega) _
    calc
      _ ≤ (4*C*c^2)*q^2+q^2 := Nat.add_le_add mag pos
      _ = (4*C*c^2+1)*q^2 := by ring
      _ < q*q^2 := Nat.mul_lt_mul_of_pos_right (by omega) pos
      _ = q^3 := by ring
      _ ≤ 2^q := cube_le_pow q ten
  apply Nat.size_le.mpr
  change C*(j+1)^2*2^j+1 < 2^(j+q)
  calc
    _ ≤ (C*(j+1)^2+1)*2^j := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_left (Nat.one_le_two_pow) _
    _ < 2^q*2^j := Nat.mul_lt_mul_of_pos_right enoughBits (Nat.two_pow_pos _)
    _ = _ := by rw [pow_add,mul_comm]

/-- For each rational a/b strictly below four, every sufficiently large j
satisfies a·size(N+1) ≤ b·(4j+3) for every cutoff N ≤ C(j+1)²2ʲ. -/
theorem of_bound (C a b j N : ℕ) (slope : a<4*b) (large : threshold C a ≤ j)
    (cap : N ≤ C*(j+1)^2*2^j) : a*(N+1).size ≤ b*(4*j+3) := by
  have bits := (Nat.size_le_size (Nat.add_le_add_right cap 1)).trans (size_bound C a j large)
  have rem : a*(j/(a+1)) ≤ j := by
    calc
      _ ≤ (a+1)*(j/(a+1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_div_le j (a+1)
  calc
    _ ≤ a*(j+j/(a+1)) := Nat.mul_le_mul_left _ bits
    _ ≤ (a+1)*j := by rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]; omega
    _ ≤ (4*b)*j := Nat.mul_le_mul_right _ slope
    _ ≤ _ := by rw [Nat.mul_add]; nlinarith only

theorem eventually (C a b : ℕ) (slope : a<4*b) :
    ∃ J, ∀ j≥J, a*(C*(j+1)^2*2^j+1).size ≤ b*(4*j+3) :=
  ⟨threshold C a, fun j large => of_bound C a b j _ slope large le_rfl⟩

end PhysicalPnp.FixedSearch.DotRadiusGrowth
