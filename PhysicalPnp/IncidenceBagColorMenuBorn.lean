import PhysicalPnp.QuantumSearchMixedAdviceDensity

/-! A normalized mixed register contributes at most the trace of each
positive measurement effect to the chance of an outcome. This pointwise
bound allows arbitrary, nonorthogonal preparations of the raw input. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum

open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density spectral)

noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Op (J : Type*) := Matrix J J ℂ
abbrev Positive (J : Type*) [Fintype J] := {E : Op J // E.PosSemidef}
def mass (E : Positive J) := E.val.trace.re
def born (ρ : Density J) (E : Positive J) := (ρ.op * E.val).trace.re

private theorem diagonal_nonneg (E : Op J) (h : E.PosSemidef) (i : J) : 0≤(E i i).re := by
  have b:=h.re_dotProduct_nonneg (Pi.single i (1:ℂ))
  simpa only [Matrix.mulVec_single_one,←Pi.single_star,star_one,single_dotProduct,one_mul] using b

theorem mass_nonneg (E : Positive J) : 0≤mass E := by
  change 0≤(∑i,E.val i i).re
  rw [Complex.re_sum]
  exact Finset.sum_nonneg (fun i _=>diagonal_nonneg _ E.property i)

theorem born_bounds (ρ : Density J) (E : Positive J) : 0≤born ρ E ∧ born ρ E≤mass E := by
  let U : Op J:=ρ.positive.1.eigenvectorUnitary
  let D : Op J:=Matrix.diagonal (fun i=>(ρ.positive.1.eigenvalues i : ℂ))
  let A : Op J:=star U * E.val * U
  have spec : ρ.op=U*D*star U:=ρ.positive.1.spectral_theorem
  have right : (U*star U : Op J)=1:=ρ.positive.1.eigenvectorUnitary.property.2
  have pos : A.PosSemidef := E.property.conjTranspose_mul_mul_same U
  have trA : A.trace=E.val.trace := by
    dsimp only [A]
    rw [Matrix.trace_mul_cycle,right,one_mul]
  have rotate : (ρ.op*E.val).trace=(D*A).trace := by
    rw [spec]
    calc
      _=(U*(D*(star U*E.val))).trace := by simp [Matrix.mul_assoc]
      _=((D*(star U*E.val))*U).trace := Matrix.trace_mul_comm ..
      _=_ := by simp [A,Matrix.mul_assoc]
  have expand : born ρ E=∑i,ρ.positive.1.eigenvalues i*(A i i).re := by
    unfold born
    rw [rotate]
    change (∑i,(D*A) i i).re=_
    simp [D,Matrix.diagonal_mul,Complex.re_sum,Complex.re_ofReal_mul]
  rw [expand]
  constructor
  · exact Finset.sum_nonneg (fun i _=>mul_nonneg (ρ.positive.eigenvalues_nonneg i) (diagonal_nonneg _ pos i))
  · have unit (i) : ρ.positive.1.eigenvalues i≤1 := (spectral ρ).mass ▸
        Finset.single_le_sum (f:=(spectral ρ).weight) (fun j _=>(spectral ρ).nonneg j) (Finset.mem_univ i)
    change _ ≤ E.val.trace.re
    rw [←trA]
    change _ ≤ (∑i,A i i).re
    rw [Complex.re_sum]
    exact Finset.sum_le_sum (fun i _=>mul_le_of_le_one_left (diagonal_nonneg _ pos _) (unit i))

def identity (J : Type*) [Fintype J] [DecidableEq J] : Positive J := ⟨1,Matrix.PosSemidef.one⟩

theorem mass_identity : mass (identity J)=(Fintype.card J : ℝ) := by simp [mass,identity]

theorem born_identity (ρ : Density J) : born ρ (identity J)=1 := by simp [born,identity,ρ.trace_one]

omit [DecidableEq J] in
theorem mass_sum (out : Fin m→Positive J) (E : Positive J) (complete : (∑o,(out o).val)=E.val) :
    (∑o,mass (out o))=mass E := by simp [mass,←complete,Matrix.trace_sum,Complex.re_sum]

omit [DecidableEq J] in
theorem born_sum (ρ : Density J) (out : Fin m→Positive J) (E : Positive J)
    (complete : (∑o,(out o).val)=E.val) : (∑o,born ρ (out o))=born ρ E := by
  simp [born,←complete,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
