import PhysicalPnp.IsingPatchLayout
import PhysicalPnp.IsingPatchMarginals
import PhysicalPnp.IsingGaugeGeometry

/-! A spatially laid-out, degree-four counterexample with a fixed two-bit
cell alphabet, unit couplers, and no coincident bond segments. -/

namespace PhysicalPnp.IsingSpatialWitness

open IsingPatchLayout (Spin State Bond len place track ends negative cost)

def energy {N : ℕ} (x : State N) := ∑ b, cost x b

theorem minimum (m : ℕ) : (∀ x : State (2*m+1), 4*m^2 ≤ energy x) ∧
    ∃ x : State (2*m+1), energy x=4*m^2 := IsingPatchLayout.physical_floor m

def label {N : ℕ} := IsingPatchMarginals.label (@len N)

private theorem station_label (e : IsingPatchNetwork.Cable N) (t : ℕ) (ht : t≤IsingPatchLayout.steps e) :
    label (IsingPatchLayout.station e t ht)=if t=IsingPatchLayout.steps e then e.1.val.2 else e.1.val.1 := by
  have pos : 0<IsingPatchLayout.steps e := by rw [← IsingPatchLayout.steps_eq]; omega
  by_cases zero : t=0
  · subst t
    simp [IsingPatchLayout.station,IsingPatchLayout.endpoint,label,IsingPatchMarginals.label,pos.ne',pos.ne]
  · by_cases last : t=IsingPatchLayout.steps e <;>
      simp [IsingPatchLayout.station,zero,last,IsingPatchLayout.endpoint,label,IsingPatchMarginals.label,pos.ne']

def predicted (m : ℕ) (b : Bond (2*m+1)) :=
  let agree := IsingMarginalGrid.agreement m label (ends b).1 (ends b).2
  if negative b then agree else 1-agree

theorem pseudo_energy {m : ℕ} (hm : 0<m) :
    (∑ b : Bond (2*m+1),predicted m b)=4*(m:ℚ)^2-1 := by
  have value (e : IsingPatchNetwork.Cable (2*m+1)) (j : Fin (len e+1)) :
      predicted m (.inr (.inr ⟨e,j⟩))=if j=Fin.last (len e) then IsingCovariance.pairAgreement m else 0 := by
    have early : j.val≠IsingPatchLayout.steps e := by have := j.isLt; rw [← IsingPatchLayout.steps_eq]; omega
    have last : j.val+1=IsingPatchLayout.steps e ↔ j.val=len e := by rw [← IsingPatchLayout.steps_eq]; omega
    simp only [predicted,negative,ends,IsingMarginalGrid.agreement_eq hm,station_label,if_neg early,last,
      decide_eq_true_eq,Fin.ext_iff,Fin.val_last]
    have diff : e.1.val.1.val≠e.1.val.2.val := fun h => e.1.property.ne (Fin.ext h)
    by_cases eq : j.val=len e <;> simp [eq,e.1.property.ne,diff]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have horizontal (b : IsingPatchLayout.Horizontal (2*m+1)) : predicted m (.inl b)=0 := by
    rcases b with ⟨i,r,c⟩
    simp [predicted,ends,negative,label,IsingPatchMarginals.label,IsingMarginalGrid.agreement_eq hm]
  have vertical (b : IsingPatchLayout.Vertical (2*m+1)) : predicted m (.inr (.inl b))=0 := by
    rcases b with ⟨i,r,c⟩
    simp [predicted,ends,negative,label,IsingPatchMarginals.label,IsingMarginalGrid.agreement_eq hm]
  simp only [horizontal,vertical,Finset.sum_const_zero,zero_add,Fintype.sum_sigma,value]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [IsingPatchNetwork.cable_count,← (IsingCovariance.integer_gap hm).1]
  push_cast
  ring

theorem no_global_law {m : ℕ} (hm : 0<m) (p : State (2*m+1)→ℚ)
    (pos : ∀ x,0≤p x) (norm : ∑ x,p x=1)
    (couplings : ∀ b : Bond (2*m+1),(∑ x,p x*(cost x b:ℚ))=predicted m b) : False := by
  have mean : (∑ x,p x*(energy x:ℚ))=4*(m:ℚ)^2-1 := by
    simp_rw [energy,Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_congr rfl (fun e _ => couplings e),pseudo_energy hm]
  have bound : 4*(m:ℚ)^2≤∑ x,p x*(energy x:ℚ) := calc
    _ = ∑ x,p x*(4*(m:ℚ)^2) := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (minimum m).1 x) (pos x)
  linarith only [mean,bound]

/-- The discrepancy can be maintained through arbitrarily many simultaneous
site queries while the physical area stays quartic in the number of logical signs. -/
theorem area_bound (N : ℕ) (positive : 0<N) : Fintype.card (IsingPatchLayout.Rectangle N)≤45*N^4 := by
  rw [IsingPatchLayout.area]
  have row : 4*N+1≤5*N := by omega
  have sq : N≤N^2 := by simpa [sq] using Nat.mul_le_mul_left N (show 1≤N from positive)
  have col : 4*N+1+4*N^2≤9*N^2 := by omega
  calc _ ≤ (N*(5*N))*(9*N^2) := Nat.mul_le_mul (Nat.mul_le_mul_left N row) col
       _ = _ := by ring

theorem normalized (m : ℕ) (sites : List (Spin (2*m+1))) (localSize : sites.length≤2*m) :
    IsingMarginalGrid.extensions m label ∅ ∅ sites=1 :=
  IsingMarginalGrid.physical_context m label sites localSize

theorem covariance {m : ℕ} (hm : 0<m) (c : Spin (2*m+1)→ℝ) :
    0≤∑ u,∑ v,c u*IsingCovariance.covariance m (label u) (label v)*c v :=
  IsingPatchMarginals.full_covariance _ hm c

theorem records (N : ℕ) (R : Finset AreaSimulation.Point) :
    Real.log (RectangleRecords.observations (@place N) track R).card =
      (RectangleRecords.visible (@place N) R).card*Real.log 2 := by
  apply RectangleRecords.log_observations
  intro a b eq
  apply IsingPatchLayout.layout_injective N
  exact Prod.ext (Prod.ext (congrArg (fun z : IsingPatchLayout.Rectangle N × Bool => z.1.1.val) eq)
    (congrArg (fun z : IsingPatchLayout.Rectangle N × Bool => z.1.2.val) eq))
    (congrArg (fun z : IsingPatchLayout.Rectangle N × Bool => z.2) eq)

theorem regional_entropy (N : ℕ) (R : Finset AreaSimulation.Point) {planck faceArea : ℝ}
    (hp : 0<planck) (scale : 4*planck*Real.log 2≤faceArea) :
    Real.log (RectangleRecords.observations (@place N) track R).card ≤
      (AreaSimulation.boundary R).card*faceArea/(4*planck) := by
  apply RectangleRecords.entropy _ _ _ hp
  rw [Fintype.card_bool]
  push_cast
  linarith only [scale]

end PhysicalPnp.IsingSpatialWitness
