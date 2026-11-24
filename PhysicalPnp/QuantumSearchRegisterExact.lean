import PhysicalPnp.QuantumSearchRegister

/-! A single coherent query can distinguish at most four addresses per
Hilbert-space dimension of message-dependent pure advice, even if the
advice kets overlap. Bessel's inequality applies to the perfectly
distinguished post-query kets before the common final isometry. -/

namespace PhysicalPnp.QuantumSearchRegister

open QuantumSearchHybrid (State flip success)
open scoped InnerProductSpace
open private concentrated from PhysicalPnp.QuantumSearchOne

noncomputable section
variable {A X K : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem overlap_flip (v : State X K) (unit : ‖v‖=1) (i : X) :
    ⟪QuantumSearchHybrid.flip i v,v⟫_ℂ=((1-2*‖v i‖^2:ℝ):ℂ) := by
  rw [PiLp.inner_apply]
  have each (j : X) :
      ⟪QuantumSearchHybrid.flip i v j,v j⟫_ℂ=⟪v j,v j⟫_ℂ - if j=i then 2*(‖v i‖:ℂ)^2 else 0 := by
    by_cases eq : j=i
    · subst j; simp [QuantumSearchHybrid.flip,QuantumSearchHybrid.pack,inner_self_eq_norm_sq_to_K]; ring
    · simp [QuantumSearchHybrid.flip,QuantumSearchHybrid.pack,eq]
  simp only [each,Finset.sum_sub_distrib]
  have diag : (∑j,⟪v j,v j⟫_ℂ)=(1:ℂ) := by
    rw [←PiLp.inner_apply (x:=v) (y:=v),inner_self_eq_norm_sq_to_K,unit]; norm_num
  rw [diag]
  push_cast
  simp

private theorem occupied (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1) :
    (∑i, ‖d.load (z i) i‖^2)≤Fintype.card A := by
  have result := aggregate d z unit 0
  simpa [finalState,evolve] using result

omit [DecidableEq A] in
private theorem marked_orthonormal (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (perfect : ∀i,success (reader d (z i) (unit i)) 1 i=1) :
    Orthonormal ℂ (fun i=>QuantumSearchHybrid.flip i (d.load (z i))) := by
  let v := fun i=>QuantumSearchHybrid.flip i (d.load (z i))
  have off (i j : X) (diff : j≠i) : d.steps 0 (v i) j=0 :=
    concentrated (reader d (z i) (unit i)) i (perfect i) j diff
  constructor
  · intro i
    have norm := QuantumSearchHybrid.normalized (reader d (z i) (unit i)) (some i) 1
    change ‖d.steps 0 (v i)‖=1 at norm
    simpa only [LinearIsometry.norm_map] using norm
  · intro i j diff
    change ⟪v i,v j⟫_ℂ=0
    rw [←(d.steps 0).inner_map_map,PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases same : k=i
    · subst k; rw [off j i diff,inner_zero_right]
    · rw [off i k same,inner_zero_left]

private theorem overlap_budget (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (perfect : ∀i,success (reader d (z i) (unit i)) 1 i=1) :
    (∑i,(1-2*‖d.load (z i) i‖^2)^2)≤(Fintype.card A : ℝ) := by
  let v := fun i=>QuantumSearchHybrid.flip i (d.load (z i))
  have ortho : Orthonormal ℂ v := marked_orthonormal d z unit perfect
  have per (i : X) : (1-2*‖d.load (z i) i‖^2)^2≤∑a,‖⟪v i,d.load (mode a)⟫_ℂ‖^2 := by
    have re := overlap_flip (d.load (z i)) ((d.load.norm_map _).trans (unit i)) i
    have coord := congrArg (fun y=>⟪v i,d.load y⟫_ℂ) (expand (z i))
    simp only [map_sum,map_smul,inner_sum,inner_smul_right] at coord
    have cs := combination (z i) (unit i) (fun a=>⟪v i,d.load (mode a)⟫_ℂ)
    change ‖∑a,z i a*⟪v i,d.load (mode a)⟫_ℂ‖^2≤_ at cs
    rw [coord] at cs
    change ⟪v i,d.load (z i)⟫_ℂ=_ at re
    simpa only [re,Complex.norm_real,Real.norm_eq_abs,sq_abs] using cs
  calc
    _ ≤ ∑i : X,∑a : A,‖⟪v i,d.load (mode a)⟫_ℂ‖^2 := Finset.sum_le_sum (fun i _=>per i)
    _ = ∑a : A,∑i : X,‖⟪v i,d.load (mode a)⟫_ℂ‖^2 := Finset.sum_comm
    _ ≤ ∑_ : A,(1:ℝ) := Finset.sum_le_sum (fun a _=>by
      simpa [mode_norm] using ortho.sum_inner_products_le (s:=Finset.univ) (d.load (mode a)))
    _ = _ := by simp

theorem exact_dimension (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (perfect : ∀i,success (reader d (z i) (unit i)) 1 i=1) : Fintype.card X≤4*Fintype.card A := by
  let w := fun i=>‖d.load (z i) i‖^2
  let N : ℝ := Fintype.card X
  let D : ℝ := Fintype.card A
  have weight : (∑i,w i)≤D := occupied d z unit
  have budget : (∑i,(1-2*w i)^2)≤D := overlap_budget d z unit perfect
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X=>(1:ℝ)) (fun i=>1-2*w i)
  simp only [one_mul,one_pow,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at cs
  have pos : 0≤N := Nat.cast_nonneg _
  have bound : (N-2*∑i,w i)^2≤N*D := cs.trans (mul_le_mul_of_nonneg_left budget pos)
  by_contra! small
  have big : 4*D<N := by dsimp [D,N]; exact_mod_cast small
  have gap := pow_le_pow_left₀ (by linarith : 0≤N/2) (show N/2≤N-2*∑i,w i by linarith) 2
  have positive : 0<N := lt_of_le_of_lt (by dsimp [D]; positivity) big
  nlinarith only [gap,bound,mul_pos positive (sub_pos.mpr big)]

end
end PhysicalPnp.QuantumSearchRegister
