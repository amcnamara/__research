import PhysicalPnp.IsingGaugeReadout
import PhysicalPnp.FirstSymbolControl

/-! Attenuation of the co-located two-spin signal. Conditioning the local
reference on one of its symmetric orientations leaves a single free leaf. -/

namespace PhysicalPnp.IsingGaugeNoise

open LocalReferenceSpin (Formula)
open IsingGaugeReadout (Side population ends)
open IsingGaugeGrid (Vertex Edge State gauge referenceSite readAt)
open PlanarVerifierReadout (refRow columns columns_pos)

abbrev leaf (F : Formula d) : Vertex F := .inl (IsingGrid.readBit F)
abbrev far (F : Formula d) : Vertex F := .inl (.horizontal (refRow F) (⟨0,columns_pos F⟩ : Fin (columns F)).succ)
abbrev wire (F : Formula d) : Edge F := .inl (IsingLayout.referenceEdge F)

private theorem read_fixed (F : Formula d) (s : State F) (fixed : gauge F s (referenceSite F)=false) :
    readAt F (referenceSite F) s=s (leaf F) := by
  simp [readAt,IsingGaugeGrid.decoded,IsingGaugeGrid.flipBit,fixed,IsingGaugeGrid.data]

private def changeLeaf (F : Formula d) (b : Bool) (s : State F) := Function.update s (leaf F) b

private theorem gauge_update (F : Formula d) (s : State F) (b : Bool) (p : IsingGaugeGrid.Site F) :
    gauge F (changeLeaf F b s) p = gauge F s p := by
  change Function.update s (leaf F) b (.inr p) = _
  exact Function.update_of_ne (by intro h; cases h) _ _

private def repin (F : Formula d) (a b : Bool) : Side F a ≃ Side F b where
  toFun s := ⟨changeLeaf F b s.val,(gauge_update F _ _ _).trans s.property.1,by
    rw [read_fixed _ _ ((gauge_update F _ _ _).trans s.property.1)]; exact Function.update_self ..⟩
  invFun s := ⟨changeLeaf F a s.val,(gauge_update F _ _ _).trans s.property.1,by
    rw [read_fixed _ _ ((gauge_update F _ _ _).trans s.property.1)]; exact Function.update_self ..⟩
  left_inv s := by
    apply Subtype.ext
    have h := (read_fixed F s.val s.property.1).symm.trans s.property.2
    simpa only [changeLeaf,Function.update_idem,← h] using Function.update_eq_self (leaf F) s.val
  right_inv s := by
    apply Subtype.ext
    have h := (read_fixed F s.val s.property.1).symm.trans s.property.2
    simpa only [changeLeaf,Function.update_idem,← h] using Function.update_eq_self (leaf F) s.val

def background (F : Formula d) (s : Side F false) :=
  ∑ e ∈ Finset.univ.erase (wire F), (IsingGaugeGrid.bond F e).cost s.val

def neighbor (F : Formula d) (s : Side F false) := s.val (far F)

theorem split_energy (F : Formula d) (b : Bool) (s : Side F false) :
    IsingGaugeGrid.energy F (repin F false b s).val = PlanarLeafNoise.leafEnergy (background F) (neighbor F) b s := by
  unfold IsingGaugeGrid.energy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (wire F))]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro e he
    have wrong := (Finset.mem_erase.mp he).1
    have avoid := mt (IsingGaugeGrid.read_incident_iff F e).mp wrong
    have same (k : Bool) (h : (IsingGaugeGrid.port F e k).1≠leaf F) :
        (IsingGaugeGrid.endpoint F e k).eval (changeLeaf F b s.val)=(IsingGaugeGrid.endpoint F e k).eval s.val := by
      simp only [IsingGaugeGrid.endpoint,IsingGates.Lit.eval_spin,changeLeaf,Function.update_of_ne h]
    exact congrArg₂ HotChain.mismatch (same false (fun h => avoid (Or.inl h))) (same true (fun h => avoid (Or.inr h)))
  · change HotChain.mismatch (Function.update s.val (leaf F) b (leaf F)) (Function.update s.val (leaf F) b (far F))=_
    have diff : far F≠leaf F := by simp [far,leaf,IsingGrid.readBit]
    rw [Function.update_self,Function.update_of_ne diff]
    rfl

theorem mixture (F : Formula d) (n : ℕ) :
    population F n = ReferenceReadout.occupancy (PlanarLeafNoise.leafEnergy (background F) (neighbor F) false)
      (PlanarLeafNoise.leafEnergy (background F) (neighbor F) true) (DecoratedSampling.effective n) := by
  rw [IsingGaugeReadout.relative_pair,IsingPaths.population,IsingPaths.sectors _ _ n 0 (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)]
  have eq (b : Bool) : Gibbs.partition (fun s => IsingPaths.macroEnergy (ends F b) s-0) (DecoratedSampling.effective n) =
      Gibbs.partition (PlanarLeafNoise.leafEnergy (background F) (neighbor F) b) (DecoratedSampling.effective n) := by
    unfold Gibbs.partition
    rw [← (repin F false b).sum_comp (fun s => DecoratedSampling.effective n^(IsingPaths.macroEnergy (ends F b) s-0))]
    simp only [Nat.sub_zero,IsingGaugeReadout.macro_eq,split_energy]
  simp only [ReferenceReadout.occupancy,eq]

/-- Even at one measurement site the marked wire mixes the relative bit
through n+1 microscopic links. This bound holds for every input formula. -/
theorem centered (F : Formula d) (n : ℕ) : |population F n-1/2| ≤ 1/(2*(3:ℚ)^(n+1)) := by
  rw [mixture]
  let q := FixedBathWire.radix n
  have qpos : 0<q := Nat.zero_lt_of_lt (FixedBathWire.radix_gt _)
  have qne : (q:ℚ)≠0 := by exact_mod_cast qpos.ne'
  have sub : 1-HotReadout.fugacity q = 1/(q:ℚ) := by rw [HotReadout.fugacity_eq qpos]; ring
  have add : 1+HotReadout.fugacity q = (2*(q:ℚ)-1)/q := by rw [HotReadout.fugacity_eq qpos]; field_simp; ring
  have scale : 2*(q:ℚ)=3^(n+1)+1 := by exact_mod_cast FixedBathWire.twice_radix n
  apply (PlanarLeafNoise.leaf_bound _ _ (DecoratedSampling.effective_pos n) (HotReadout.fugacity_mem qpos).2).trans_eq
  change (1-HotReadout.fugacity q)/(2*(1+HotReadout.fugacity q))=_
  rw [sub,add,← mul_div_assoc,div_div_div_cancel_right₀ qne,scale,add_sub_cancel_right]

def rate (F : Formula d) (n : ℕ) : ℝ := (population F n : ℚ)

private theorem band (F : Formula d) {n l : ℕ} (len : n≤l) :
    |rate F l-1/2| ≤ (1/(3:ℝ)^(n+1))/2 := by
  have less := Rat.cast_le (K:=ℝ) |>.mpr (centered F l)
  calc |rate F l-1/2| ≤ 1/(2*(3:ℝ)^(l+1)) := by simpa [rate] using less
       _ ≤ 1/(2*(3:ℝ)^(n+1)) := by
         apply one_div_le_one_div_of_le (by positivity)
         exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : 1≤(3:ℝ)) (Nat.add_le_add_right len 1)) (by norm_num)
       _ = _ := by rw [div_div,mul_comm]

open private denominator_budget probability width_lt_one from PhysicalPnp.PlanarLeafNoise

theorem calibrated_shots (F : Formula d) (G : Formula d') (w : ℕ) {t : ℕ} (test : Precision.ShotTest t)
    (yes : 2/3 ≤ test.accept (rate F (IsingGaugeReadout.length F w)))
    (no : test.accept (rate G (IsingGaugeReadout.length G w)) ≤ 1/3) : 9^(w+1)≤t := by
  have left := band F (n:=w+1) (l:=IsingGaugeReadout.length F w) (le_max_left _ _)
  have right := band G (n:=w+1) (l:=IsingGaugeReadout.length G w) (le_max_left _ _)
  have small := width_lt_one (w+1)
  have h := denominator_budget left right (ThermalShotNoise.classical_bound
    (probability small left) (probability small right) test yes no)
  rw [pow_succ] at h
  omega

open FirstSymbolControl (formula input)

theorem first_bit (b : Bool) (k : ℕ) : IsingGaugeReadout.read (formula b k) (k+1) =
    if b then 2^(k+1+1)-1 else 0 :=
  (IsingGaugeReadout.verifier_count FirstSymbolControl.verifier (input b k) (k+1) 1
    (FirstSymbolControl.total _ _)).trans (FirstSymbolControl.certificate_count ..)

theorem same_length (k : ℕ) :
    IsingGaugeReadout.length (formula true k) (k+1) = IsingGaugeReadout.length (formula false k) (k+1) := by
  have geo := FirstSymbolControl.same_geometry k
  simp only [IsingGaugeReadout.length,IsingGaugeGrid.edge_count,PlanarVerifierReadout.maxEnergy,geo.1,geo.2]

theorem rates_differ (k : ℕ) : population (formula true k) (IsingGaugeReadout.length (formula true k) (k+1)) ≠
    population (formula false k) (IsingGaugeReadout.length (formula false k) (k+1)) := by
  intro eq
  have same : IsingGaugeReadout.read (formula true k) (k+1)=IsingGaugeReadout.read (formula false k) (k+1) := by
    unfold IsingGaugeReadout.read
    rw [eq,same_length]
  rw [first_bit,first_bit] at same
  simp only [if_true,Bool.false_eq_true,if_false] at same
  have gt := one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : k+1+1≠0)
  omega

theorem ten_bit_shots {t : ℕ} (test : Precision.ShotTest t)
    (yes : 2/3≤test.accept (rate (formula true 9) (IsingGaugeReadout.length (formula true 9) 10)))
    (no : test.accept (rate (formula false 9) (IsingGaugeReadout.length (formula false 9) 10))≤1/3) :
    31381059609≤t := calibrated_shots _ _ 10 test yes no

end PhysicalPnp.IsingGaugeNoise
