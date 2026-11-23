import PhysicalPnp.FlaggedQubit
import PhysicalPnp.SignedCutSpindleIsing

/-! Five preparations of a flagged qubit on the odd spindle. Every common
binary measurement gives nonnegative signed variation. Optimizing the
measurement independently on each bond instead gives exactly −2/5. -/

namespace PhysicalPnp.SignedCutQubitSpindle

open FlaggedQubit
open SignedCutSpindle (Vertex Bond Spoke Demand ising flat)

noncomputable def rim : Fin 3→Plane := ![(1,0),(-1,0),(7/25,24/25)]
noncomputable def axis : Fin 3→Plane := ![(1,0),(-4/5,-3/5),(-3/5,4/5)]
noncomputable def length : Fin 3→ℝ := ![2,8/5,6/5]

theorem rim_unit (i : Fin 3) : UnitAxis (rim i) := by fin_cases i <;> norm_num [UnitAxis,rim,Matrix.cons_val]
theorem axis_unit (i : Fin 3) : UnitAxis (axis i) := by fin_cases i <;> norm_num [UnitAxis,axis,Matrix.cons_val]
theorem length_pos (i : Fin 3) : 0<length i := by fin_cases i <;> norm_num [length,Matrix.cons_val]

private theorem chord (i : Fin 3) :
    (rim i).1-(rim (finRotate 3 i)).1=length i*(axis i).1 ∧
    (rim i).2-(rim (finRotate 3 i)).2=length i*(axis i).2 := by
  fin_cases i
  · change (1:ℝ)-(-1)=2*1 ∧ (0:ℝ)-0=2*0
    norm_num
  · change (-1:ℝ)-7/25=8/5*(-4/5) ∧ (0:ℝ)-24/25=8/5*(-3/5)
    norm_num
  · change (7/25:ℝ)-1=6/5*(-3/5) ∧ (24/25:ℝ)-0=6/5*(4/5)
    norm_num

noncomputable def value (e : Effect) : Vertex 3→ℝ := Sum.elim (hubValue e) (fun i => rimValue e (rim i))
theorem band (e : Effect) : SignedCutField.InBand 1 (value e) := by
  rintro (f|i)
  · exact hub_band e f
  · exact rim_band e _ (rim_unit i)

noncomputable def bias (e : Effect) (b : Bond 3) := |value e ((ising 3).left b)-value e ((ising 3).right b)|
noncomputable def target : Bond 3→ℝ
  | .inl _ => 1/2
  | .inr none => 1
  | .inr (some i) => length i/2

theorem upper (e : Effect) (b : Bond 3) : bias e b≤target b := by
  rcases b with ⟨f,i⟩|(_|i)
  · exact hub_rim_bound e f (rim i) (rim_unit i)
  · obtain ⟨a,b⟩ := hub_band e false
    obtain ⟨c,d⟩ := hub_band e true
    change |hubValue e false-hubValue e true|≤1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact rim_pair_bound e _ _ (axis i) (length i) (length_pos i).le (axis_unit i) (chord i).1 (chord i).2

noncomputable def best : Bond 3→Effect
  | .inl _ => flagTest
  | .inr none => flagTest
  | .inr (some i) => polarTest (axis i) (axis_unit i)

theorem attained (b : Bond 3) : bias (best b) b=target b := by
  rcases b with ⟨f,i⟩|(_|i)
  · cases f <;> norm_num [bias,value,ising,SignedCutSpindle.network,best,target,flagTest,hubValue,rimValue,dot]
  · norm_num [bias,value,ising,SignedCutSpindle.network,best,target,flagTest,hubValue]
  · change |rimValue (polarTest (axis i) (axis_unit i)) (rim i)-rimValue (polarTest (axis i) (axis_unit i)) (rim (finRotate 3 i))|=length i/2
    rw [rim_pair_hit _ _ (axis i) (length i) (axis_unit i) (chord i).1 (chord i).2,abs_of_nonneg (by have := length_pos i; positivity)]

noncomputable def signed (table : Bond 3→ℝ) := ∑ b,(SignedCut.polarity (ising 3) (flat 3) b:ℝ)*table b

theorem stable : ∀ S,0≤SignedCut.weight (ising 3) (flat 3) S :=
  (SignedCut.optimal_iff _ _).mpr (SignedCutSpindle.flat_optimal_iff 3 |>.mpr (by decide))

theorem scalar_score (u : Vertex 3→ℝ) (h : SignedCutField.InBand 1 u) :
    0≤SignedCutCoarea.variation (ising 3) (flat 3) u := by
  simpa only [Int.cast_zero,mul_zero] using SignedCutField.binary_lower _ _ 0 stable zero_lt_one u h

theorem common_score (e : Effect) : 0≤signed (bias e) := scalar_score (value e) (band e)

theorem signed_eq (D : Bond 3→ℝ) :
    signed D=(∑ e : Spoke 3,D (.inl e))-∑ i : Demand 3,D (.inr i) := by
  simp [signed,Fintype.sum_sum_type,SignedCut.polarity,SignedCut.cost,ising,flat,
    IsingSignedPatch.edgeCost,HotChain.mismatch,sub_eq_add_neg]

theorem optimal_score : signed target= -2/5 := by
  rw [signed_eq,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [target,Fin.sum_univ_three,show length 0=2 by rfl,show length 1=8/5 by rfl,show length 2=6/5 by rfl]

/-- Some demand pair loses at least one tenth of its individually attainable
probability difference under any one common binary measurement. -/
theorem shared_loss (e : Effect) : ∃ i : Demand 3,1/10≤target (.inr i)-bias e (.inr i) := by
  by_contra! small
  have deficits : ∑ i : Demand 3,(target (.inr i)-bias e (.inr i)) < 2/5 := by
    calc _ < ∑ _ : Demand 3,(1/10:ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => small i)
         _ = 2/5 := by norm_num [SignedCutSpindle.Demand]
  rw [Finset.sum_sub_distrib] at deficits
  have spokes := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => upper e (.inl i))
  have common := common_score e
  have opt := optimal_score
  rw [signed_eq] at common opt
  linarith only [spokes,common,opt,deficits]

/-- The total variation of the classical outcomes of any single common
finite measurement is a nonnegative combination of scalar cut tests. -/
theorem common_outcomes [Fintype A] (p : A→Vertex 3→ℝ) (h : ∀ a,SignedCutField.InBand 1 (p a)) :
    0≤signed (fun b => (∑ a,|p a ((ising 3).left b)-p a ((ising 3).right b)|)/2) := by
  have add := Finset.sum_nonneg (s:=Finset.univ) (fun a _ => scalar_score (p a) (h a))
  unfold signed SignedCutCoarea.variation at *
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  exact div_nonneg add (by norm_num)

end PhysicalPnp.SignedCutQubitSpindle
