import PhysicalPnp.FixedSearchDotRadius
import PhysicalPnp.FixedSearchDotRadiusGrowth

/-! Translate the actual file cutoff into a description coefficient. A
polynomial factor in j costs only an additive logarithmic term in its size. -/
namespace PhysicalPnp.FixedSearch.DotRadius

theorem cutoff_bound (j : ℕ) : cutoff j ≤ 5000*(j+1)^2*2^j := by
  let p := 2^j
  let v := (j+1)*p
  have pos : 0 < p := Nat.two_pow_pos _
  have vp : p ≤ v := by dsimp [v]; nlinarith only [Nat.zero_le (j*p)]
  have vpos : 1 ≤ v := by omega
  have nBound : dimension j ≤ 15*v := by
    simp only [dimension,span,pow_succ]
    change (4*j+6)*(p*2)+3 ≤ 15*((j+1)*p)
    nlinarith only [pos,Nat.zero_le (j*p)]
  have width : DotWitness.width (dimension j) ≤ 31*v := by dsimp [DotWitness.width]; omega
  have jSmall : j+1 ≤ p := Nat.lt_two_pow_self
  have vSquare : v ≤ p*p := Nat.mul_le_mul_right _ jSmall
  have exp : 2^(2*j+5) = 32*(p*p) := by
    rw [pow_add,two_mul,pow_add]
    dsimp [p]
    ring
  have bits : (DotWitness.width (dimension j)).size ≤ 2*j+5 := by
    apply Nat.size_le.mpr
    rw [exp]
    nlinarith only [width,vSquare,vpos]
  have factors := Nat.mul_le_mul (show 2*(DotWitness.width (dimension j)).size+3 ≤ 13*(j+1) by omega)
    (show 24*dimension j+5 ≤ 365*v by omega)
  have one : 0 < (j+1)^2*p := by positivity
  have extra : p ≤ (j+1)^2*p := Nat.le_mul_of_pos_left _ (by positivity)
  have count : (13*(j+1))*(365*v) = 4745*((j+1)^2*p) := by dsimp [v]; ring
  rw [count] at factors
  unfold cutoff
  rw [span,pow_succ]
  change 1+_+8*(p*2) ≤ 5000*(j+1)^2*p
  rw [Nat.mul_assoc 5000]
  omega

/-- For every rational coefficient below four, eventually no binary
description under that coefficient can cover all positive files through
our corresponding cutoff. Each description may fail on a different file. -/
theorem below_four (a b : ℕ) (slope : a < 4*b) :
    ∃J,∀j ≥ J,a*(cutoff j+1).size ≤ b*(4*j+3) ∧
      ClockedDescription.FailureRadius.Defeated (4*j+3) (cutoff j) := by
  refine ⟨DotRadiusGrowth.threshold 5000 a,fun j large => ⟨?_,?_⟩⟩
  · exact DotRadiusGrowth.of_bound 5000 a b j (cutoff j) slope large (cutoff_bound j)
  · exact (ClockedDescription.FailureRadius.radius_le ..).mp (radius_bound j)

theorem radius_scale (j : ℕ) :
    ClockedDescription.FailureRadius.radius (4*j+3) ≤ 5000*(j+1)^2*2^j :=
  (radius_bound j).trans (cutoff_bound j)

private theorem size_at {m k : ℕ} (lo : 2^k ≤ m) (hi : m < 2^(k+1)) : m.size = k+1 :=
  le_antisymm (Nat.size_le.mpr hi) (Nat.lt_size.mpr lo)

/-- Concrete bit lengths illustrate the finite constants. Each entry is
an upper bound on the necessary raw cutoff, whose minimum may be smaller. -/
theorem examples : (cutoff 64+1).size = 85 ∧ (cutoff 256+1).size = 281 ∧
    (cutoff 1024+1).size = 1053 := by
  have d64 : (DotWitness.width (dimension 64)).size = 75 := by
    apply size_at (k:=74) <;> norm_num [DotWitness.width,dimension,span]
  have d256 : (DotWitness.width (dimension 256)).size = 269 := by
    apply size_at (k:=268) <;> norm_num [DotWitness.width,dimension,span]
  have d1024 : (DotWitness.width (dimension 1024)).size = 1039 := by
    apply size_at (k:=1038) <;> norm_num [DotWitness.width,dimension,span]
  refine ⟨?_,?_,?_⟩
  · rw [cutoff,d64]
    apply size_at (k:=84) <;> norm_num [dimension,span]
  · rw [cutoff,d256]
    apply size_at (k:=280) <;> norm_num [dimension,span]
  · rw [cutoff,d1024]
    apply size_at (k:=1052) <;> norm_num [dimension,span]

end PhysicalPnp.FixedSearch.DotRadius
