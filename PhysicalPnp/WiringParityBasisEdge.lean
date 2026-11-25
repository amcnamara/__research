import PhysicalPnp.WiringParityBasis

/-! One edge shared by a ternary positive EXACTLY-ONE vertex and a
ternary COPY vertex carries mutually dual bases. The other four leg
matrices may be chosen independently. -/
namespace PhysicalPnp.WiringParityBasis

variable {K : Type*} [Field K]

noncomputable section

def dual (A : Binary K) : Binary K := (A⁻¹).transpose

theorem dual_pairing (A : Binary K) (unit : A.det≠0) : A.transpose * dual A=1 := by
  rw [dual,←Matrix.transpose_mul,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr unit),Matrix.transpose_one]

theorem dual_regular (A : Binary K) (unit : A.det≠0) : (dual A).det≠0 := by
  rw [dual,Matrix.det_transpose]
  intro h
  simpa only [h,zero_mul,zero_ne_one] using Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr unit)

private def inverseEntries (A : Binary K) : Binary K := fun i j =>
  (match i,j with
   | false,false => A true true
   | false,true => -A false true
   | true,false => -A true false
   | true,true => A false false) / A.det

private theorem inverse_entries (A : Binary K) (unit : A.det≠0) : A⁻¹=inverseEntries A := by
  apply Matrix.inv_eq_right_inv
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_bool,inverseEntries,Matrix.one_apply] <;>
    field_simp [unit]
  all_goals try rw [det_binary A]
  all_goals ring

theorem permanent_dual (A : Binary K) (unit : A.det≠0) :
    permanent (dual A)=permanent A / A.det^2 := by
  rw [dual,inverse_entries A unit]
  simp only [permanent,Matrix.transpose_apply,inverseEntries,div_eq_mul_inv,inv_pow]
  ring

theorem exactOne_axis (A B C : Binary K) (uB : B.det≠0) (uC : C.det≠0)
    (h : Definite (change A B C (exactOne K))) : 2*A false false*A true false=0 := by
  have obstruct := mixed_zero _ h
  rw [mixed_exactOne] at obstruct
  exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp obstruct).resolve_right uC)).resolve_right uB)

theorem copy_permanent (A B C : Binary K) (uB : B.det≠0) (uC : C.det≠0)
    (h : Definite (change A B C (copy K))) : permanent A=0 := by
  have obstruct := mixed_zero _ h
  rw [mixed_copy] at obstruct
  exact (mul_eq_zero.mp ((mul_eq_zero.mp obstruct).resolve_right uC)).resolve_right uB

private theorem determinant_forms (A : Binary K) (p : permanent A=0) :
    A.det=2*A false false*A true true ∧ A.det= -(2*A false true*A true false) := by
  rw [det_binary]; unfold permanent at p
  constructor
  · linear_combination -p
  · linear_combination p

theorem incompatible_measures (A : Binary K) (unit : A.det≠0) (p : permanent A=0) :
    2*A false false*A true false≠0 := by
  obtain ⟨diagonal,off⟩ := determinant_forms A p
  have two : (2:K)≠0 := fun h => unit (by simp [diagonal,h])
  have first : A false false≠0 := fun h => unit (by simp [diagonal,h])
  have second : A true false≠0 := fun h => unit (by simp [off,h])
  exact mul_ne_zero (mul_ne_zero two first) second

/-- A single shared edge suffices. The four matrices at its neighboring
ports are arbitrary invertible binary frames. -/
theorem shared_edge (A B C D E : Binary K) (a : A.det≠0) (b : B.det≠0) (c : C.det≠0)
    (d : D.det≠0) (e : E.det≠0) :
    ¬(Definite (change A B C (exactOne K)) ∧ Definite (change (dual A) D E (copy K))) := by
  rintro ⟨clause,variableVertex⟩
  have p := copy_permanent (dual A) D E d e variableVertex
  rw [permanent_dual A a,div_eq_zero_iff] at p
  exact incompatible_measures A a (p.resolve_right (pow_ne_zero _ a)) (exactOne_axis A B C b c clause)

theorem common_basis (A : Binary K) (unit : A.det≠0) :
    ¬(Definite (change A A A (exactOne K)) ∧ Definite (change (dual A) (dual A) (dual A) (copy K))) :=
  shared_edge A A A (dual A) (dual A) unit unit unit (dual_regular A unit) (dual_regular A unit)

theorem copy_characteristic_two (two : (2:K)=0) (A B C : Binary K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) : ¬Definite (change A B C (copy K)) := by
  intro h
  obtain ⟨d,_⟩ := determinant_forms A (copy_permanent A B C b c h)
  exact a (by simp [d,two])

end
end PhysicalPnp.WiringParityBasis
