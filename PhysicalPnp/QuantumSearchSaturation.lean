import PhysicalPnp.QuantumSearchRegisterExact

/-! Saturating the one-query bound fixes every pre-query marked-address
weight, for any pure side records and arbitrary work Hilbert space. -/

namespace PhysicalPnp.QuantumSearchRegister

open QuantumSearchHybrid (success)
open private occupied overlap_budget from PhysicalPnp.QuantumSearchRegisterExact

noncomputable section
variable {A X K : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The sum of the squared deviations from the quarter-weight criterion is
charged to the shortfall of the number of targets from four per dimension. -/
theorem weight_deficit (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (perfect : ∀i,success (reader d (z i) (unit i)) 1 i=1) :
    16*(∑i,(‖d.load (z i) i‖^2-1/4)^2)≤3*(4*(Fintype.card A:ℝ)-(Fintype.card X:ℝ)) := by
  let w := fun i=>‖d.load (z i) i‖^2
  have occ : (∑i,w i)≤(Fintype.card A:ℝ) := occupied d z unit
  have overlap : (∑i,(1-2*w i)^2)≤(Fintype.card A:ℝ) := overlap_budget d z unit perfect
  have per (i : X) : 16*(w i-1/4)^2=4*(1-2*w i)^2+8*w i-3 := by ring
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>per i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at eq
  change 16*(∑i,(w i-1/4)^2)≤_
  linarith

theorem quarter (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (perfect : ∀i,success (reader d (z i) (unit i)) 1 i=1)
    (full : Fintype.card X=4*Fintype.card A) (i : X) : ‖d.load (z i) i‖^2=1/4 := by
  have total := weight_deficit d z unit perfect
  have count : (Fintype.card X:ℝ)=4*(Fintype.card A:ℝ) := by exact_mod_cast full
  rw [count,sub_self,mul_zero] at total
  have one := Finset.single_le_sum (f:=fun j=>(‖d.load (z j) j‖^2-1/4)^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [total,one,sq_nonneg (‖d.load (z i) i‖^2-1/4)]

end
end PhysicalPnp.QuantumSearchRegister
