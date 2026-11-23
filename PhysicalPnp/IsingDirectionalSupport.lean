import PhysicalPnp.IsingDirectionalStability
import PhysicalPnp.IsingImprovementRadius

/-! The scalar variation may decrease at every amplitude while being stable
under all perturbations of at most 2N physical coordinates. The support
bound holds around every constant field, with arbitrary real site values. -/

namespace PhysicalPnp.IsingDirectionalSupport

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order)
open IsingImprovement (graph reference weight)
open IsingDirectionalStability (potential)
open IsingImprovementRadius (count)
open IsingPatchLayout (Spin)
open SignedCutCoarea (threshold)

noncomputable def deviations [Fintype V] (u : V→ℝ) (c : ℝ) :=
  (Finset.univ.filter (fun i => u i≠c)).card

private theorem minority_le (u : Spin N→ℝ) (c t : ℝ) :
    min (count (threshold u t)) (count (fun i => !(threshold u t i)))≤deviations u c := by
  by_cases hc : t≤c
  · refine (min_le_right _ _).trans (Finset.card_le_card ?_)
    intro i hi
    have h : ¬t≤u i := by simpa [threshold] using (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => h (eq ▸ hc)⟩
  · refine (min_le_left _ _).trans (Finset.card_le_card ?_)
    intro i hi
    have h : t≤u i := by simpa [threshold] using (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => hc (eq ▸ h)⟩

theorem band_support (F : Formula d) (u : Spin (order F)→ℝ) (c : ℝ)
    (band : SignedCutField.InBand 1 u) (down : potential F u<0) :
    2*order F+1≤deviations u c := by
  obtain ⟨t,_,low⟩ := SignedCutCoarea.threshold_below (graph F) (reference F) u
    (fun i => (band i).1) (fun i => (band i).2) down
  have cut : weight F (threshold u t)<0 := by exact_mod_cast low
  exact (IsingImprovementRadius.both_sides F _ cut).trans (minority_le u c t)

private theorem normalize [Fintype V] [Fintype E] (G : SignedCut.Network V E) (x : V→Bool)
    (u : V→ℝ) (c : ℝ) (down : SignedCutCoarea.variation G x u<0) :
    ∃ v b,SignedCutField.InBand 1 v ∧ SignedCutCoarea.variation G x v<0 ∧ deviations v b≤deviations u c := by
  let M : ℝ := 1+∑ i,|u i|
  have mpos : 0<M := by dsimp [M]; positivity
  let v := fun i => (u i+M)/(2*M)
  have band : SignedCutField.InBand 1 v := by
    intro i
    have small : |u i|≤∑ j,|u j| := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
    obtain ⟨lo,hi⟩ := abs_le.mp small
    change 0≤(u i+M)/(2*M) ∧ (u i+M)/(2*M)≤1
    exact ⟨div_nonneg (by dsimp [M]; linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by dsimp [M]; linarith)⟩
  let denom := (2*M)⁻¹
  have dpos : 0<denom := by dsimp [denom]; positivity
  have value : SignedCutCoarea.variation G x v=denom*SignedCutCoarea.variation G x u := by
    unfold SignedCutCoarea.variation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have diff : v (G.left e)-v (G.right e)=
        (u (G.left e)-u (G.right e))*denom := by dsimp [v,denom]; ring
    rw [diff,abs_mul,abs_of_pos dpos]
    ring
  refine ⟨v,(c+M)/(2*M),band,value.trans_lt (mul_neg_of_pos_of_neg dpos down),Finset.card_le_card ?_⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => (Finset.mem_filter.mp hi).2 ?_⟩
  change (u i+M)/(2*M)=(c+M)/(2*M)
  rw [eq]

theorem support_lower (F : Formula d) (u : Spin (order F)→ℝ) (c : ℝ) (down : potential F u<0) :
    2*order F+1≤deviations u c := by
  obtain ⟨v,b,band,neg,fewer⟩ := normalize (graph F) (reference F) u c down
  exact (band_support F v b band neg).trans fewer

theorem sparse_stability (F : Formula d) (u : Spin (order F)→ℝ) (c : ℝ)
    (sparse : deviations u c≤2*order F) : 0≤potential F u := by
  by_contra! down
  have many := support_lower F u c down
  omega

theorem one_step_support (k : ℕ) (u : Spin (order (FirstSymbolControl.formula true k))→ℝ) (c : ℝ)
    (down : potential (FirstSymbolControl.formula true k) u<0) : 8*(k+1)+1≤deviations u c := by
  have many := support_lower _ u c down
  have size := IsingImprovementRadius.witness_order FirstSymbolControl.verifier (FirstSymbolControl.input true k) (k+1) 1
  change 4*(k+1)≤order (FirstSymbolControl.formula true k) at size
  omega

end PhysicalPnp.IsingDirectionalSupport
