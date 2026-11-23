import PhysicalPnp.IsingFanoCharges
import PhysicalPnp.IsingFanoWitness
import PhysicalPnp.IsingSquareBonds

/-! A 28-spin unit-bond system whose moment table passes every odd integer
charge test and predicts energy 168, even though its attained minimum is 176. -/

namespace PhysicalPnp.IsingFanoEnergy

open IsingFano (Reading Point gram coeff)
open IsingFanoWitness (Test charge)
open IsingSquareBonds (Edge baseline coupling energy predicted)

abbrev matrix (i j : Reading) : ℝ := (gram i j : ℝ)

theorem null_row (w : Test) : IsingParityWitness.form (charge w) matrix=0 := by
  have h := IsingFanoCharges.form_identity (charge w)
  have zero (p : Point) : (∑ i, charge w i*coeff i p)=0 := IsingFanoWitness.projected_zero w p
  simp only [zero,Int.cast_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at h
  change 3*IsingParityWitness.form (charge w) matrix=0 at h
  linarith

theorem candidate_zero : IsingSquareBonds.candidate charge matrix=0 := by
  simp [IsingSquareBonds.candidate,null_row]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bond_count : Fintype.card (Edge charge)=476 := by
  rw [IsingSquareBonds.edge_count]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem trace_value : (∑ i, coupling charge i i)=140 := by decide +kernel

theorem baseline_value : baseline charge = -336 := by
  rw [IsingSquareBonds.baseline,bond_count,trace_value]
  decide

theorem predicted_energy : predicted charge matrix=168 := by
  have diag (i : Reading) : matrix i i=1 := by simp [matrix,IsingFano.diagonal]
  have h := IsingSquareBonds.moment_identity charge matrix diag
  rw [candidate_zero,baseline_value] at h
  norm_num at h
  linarith

theorem minimum (x : Reading→Bool) : 176≤energy charge x := by
  have h := IsingSquareBonds.spin_identity charge x
  change IsingFanoWitness.energy x=baseline charge+2*(energy charge x:ℤ) at h
  rw [baseline_value] at h
  have lower := IsingFanoWitness.ground_lower x
  omega

theorem minimum_attained : energy charge IsingFanoWitness.exampleSpin=176 := by
  have h := IsingSquareBonds.spin_identity charge IsingFanoWitness.exampleSpin
  change IsingFanoWitness.energy IsingFanoWitness.exampleSpin=baseline charge+2*(_ : ℤ) at h
  rw [IsingFanoWitness.ground_attained,baseline_value] at h
  omega

/-- Every physically realizable pair table predicts the mean of the bond costs.
The eight-unit gap rules out all finite joint laws, including arbitrary mixtures. -/
theorem no_joint {S : Type*} [Fintype S] (p : S→ℝ) (obs : S→Reading→Bool)
    (nonnegative : ∀ s, 0≤p s) (normalized : ∑ s,p s=1) :
    IsingParityWitness.moment p obs≠matrix := by
  intro equal
  have mean := IsingSquareBonds.physical_mean charge p obs normalized
  rw [equal,predicted_energy] at mean
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (show (176:ℝ)≤(energy charge (obs s):ℝ) by exact_mod_cast minimum (obs s))
      (nonnegative s))
  rw [← Finset.sum_mul,normalized,one_mul,← mean] at bound
  norm_num at bound

theorem gap_with_all_odd_tests :
    (∀ a : Reading→ℝ, 0≤∑ i,∑ j,a i*matrix i j*a j) ∧
    (∀ c : Reading→ℤ, Odd (∑ i,c i) → 1≤IsingParityWitness.form c matrix) ∧
    predicted charge matrix=168 ∧ (∀ x,176≤energy charge x) ∧
    energy charge IsingFanoWitness.exampleSpin=176 :=
  ⟨IsingFanoCharges.psd,IsingFanoCharges.all_odd,predicted_energy,minimum,minimum_attained⟩

end PhysicalPnp.IsingFanoEnergy
