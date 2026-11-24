import PhysicalPnp.DetectorPlacementDrivenTemperature
import PhysicalPnp.DetectorPlacementWorkspace

/-! Temperature drive and preparation of a finite hidden workspace contribute
separate factors to the visible first-entry bound. Transitions may freely
change or correlate the hidden state while obeying the visible radius. -/
namespace PhysicalPnp.DetectorPlacement.DrivenJoint

open Std.Sat Cooling Neighborhood GibbsBarrier
open Environment (Joint Prepared)
open DetectorPlacementDriven (window killed)
open Driven (multiplier width variation)
open scoped BigOperators
open private envelope_scale envelope_nonneg from PhysicalPnp.DetectorPlacementDrivenTemperature

noncomputable section
variable {A : Type*} [Fintype A]

/-- Only the initial likelihood ratio D and the successive prefix variations
survive in this bound. No count of states of the hidden register appears. -/
theorem schedule_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (π : A→ℝ) (hπ : ∀a,0≤π a) (norm : ∑a,π a=1)
    (D : ℝ) (hD : 0≤D) (μ : Joint n A→ℝ) (hμ : ∀u,0≤μ u) (prep : Prepared π D μ)
    (K : ℕ→Kernel (Joint n A)) (t r : ℕ) (hβ : ∀j,j<t→0≤β j)
    (loc : ∀j,j<t→Environment.bounded (K j) r)
    (inv : ∀j,j<t→Environment.stable F (β j) π (K j)) :
    Environment.scheduleHit F μ (window K 0 t) ≤
      D*(((punctured z r).card:ℝ)/(2:ℝ)^n) * ∑j∈Finset.range t,multiplier F β j := by
  let goal (u : Joint n A) := u.1∈ground F
  let B:=punctured z r
  let full:=B ×ˢ (Finset.univ : Finset A)
  let w (j : ℕ) (u : Joint n A) := Driven.envelope F β j u.1*(D*π u.2)
  let scale (j : ℕ) := D*(multiplier F β j/(2:ℝ)^n/factor F (β j))
  have positive (j) : 0≤scale j := by dsimp [scale,multiplier,factor]; positivity
  have weight (j) (u : Joint n A) : w j u=scale j*Environment.weight F (β j) π u := by
    dsimp [w,scale,Environment.weight]; rw [envelope_scale]; ring
  have hw (j) (u : Joint n A) : 0≤w j u := mul_nonneg (envelope_nonneg ..) (mul_nonneg hD (hπ u.2))
  have initial (u : Joint n A) (found : goal u) : μ u=0 := by
    have h:=prep u; rw [Locality.zero_start F u.1 found,zero_mul] at h
    exact le_antisymm h (hμ u)
  have base (u : Joint n A) : μ u≤w 0 u := by
    apply (prep u).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hD (hπ u.2))
    rw [envelope_scale,show multiplier F β 0=1 by simp [multiplier,variation],div_div]
    exact Locality.warm F _ _
  have stable (j) (hj : j<t) : Subinvariant (K j) (w j) := by
    intro y
    simpa only [weight,mul_assoc,Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (inv j hj y) (positive j)
  have transfer (j) (hj : j+1<t) (u : Joint n A) (out : ¬goal u) :
      killed (K j) goal (w j) u≤w (j+1) u :=
    (DetectorPlacementDriven.killed_le _ _ _ (hw j) (stable j (by omega)) u).trans
      (mul_le_mul_of_nonneg_right (Driven.envelope_handoff F β j u.1 out) (mul_nonneg hD (hπ u.2)))
  have cut (j) (hj : j<t) : DetectorPlacementGateway.Boundary (K j) goal full := by
    intro u v out found hop
    have target : v.1=z := Finset.mem_singleton.mp (one ▸ found)
    have prior : u.1≠z := fun eq=>out (by simp [goal,one,eq])
    have jump:=loc j hj u v hop
    rw [target] at jump
    exact Finset.mem_product.mpr ⟨(mem_punctured ..).mpr ⟨prior,jump⟩,Finset.mem_univ _⟩
  have cnt:=DetectorPlacementDriven.prefix_flow goal full μ initial K w t (fun _ u _=>base u) transfer cut
  have bound (j : ℕ) (hj : j<t) : DetectorPlacementGateway.cutFlow (K j) (w j) goal full ≤
      D*((B.card:ℝ)/(2:ℝ)^n)*multiplier F β j := by
    apply (DetectorPlacementGateway.flow_le _ _ (hw j) _ full).trans
    have sum : ∑ S∈B,Locality.weight F (β j) S ≤ ∑ _S∈B,factor F (β j) := by
      apply Finset.sum_le_sum; intro S mem
      apply Locality.weight_bound F (β j) (hβ j hj)
      exact fun found=>((mem_punctured ..).mp mem).1 (Finset.mem_singleton.mp (one ▸ found))
    calc
      _ = scale j * ∑S∈B,Locality.weight F (β j) S := by
        simp only [weight,←Finset.mul_sum,full,Environment.boundary_sum F (β j) π norm]
      _ ≤ _ := mul_le_mul_of_nonneg_left sum (positive j)
      _ = _ := by
        have pos : 0<factor F (β j) := Real.exp_pos _
        simp only [Finset.sum_const,nsmul_eq_mul,scale]
        field_simp [pos.ne']; ring
  exact cnt.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j m=>bound j (Finset.mem_range.mp m)))

/-- A single drive multiplier at the last update gives a coarser bound. -/
theorem total_bound (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (π : A→ℝ) (hπ : ∀a,0≤π a) (norm : ∑a,π a=1)
    (D : ℝ) (hD : 0≤D) (μ : Joint n A→ℝ) (hμ : ∀u,0≤μ u) (prep : Prepared π D μ)
    (K : ℕ→Kernel (Joint n A)) (t r : ℕ) (hβ : ∀j,j<t→0≤β j)
    (loc : ∀j,j<t→Environment.bounded (K j) r)
    (inv : ∀j,j<t→Environment.stable F (β j) π (K j)) :
    Environment.scheduleHit F μ (window K 0 t) ≤
      (D*(t:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n)*multiplier F β (t-1) := by
  have growth : Monotone (multiplier F β) := fun _ _ h=>Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Driven.variation_mono β h) (Driven.width_nonneg F))
  have cap:=Finset.sum_le_sum (s:=Finset.range t) (g:=fun _=>multiplier F β (t-1))
    (fun j hj=>growth (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
  apply (schedule_at F z one β π hπ norm D hD μ hμ prep K t r hβ loc inv).trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by simp; ring

/-- Initializing an arbitrarily large register in its reference distribution
independently of the visible layout gives exactly D=1. -/
theorem reference_bound (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (π : A→ℝ) (hπ : ∀a,0≤π a) (norm : ∑a,π a=1)
    (K : ℕ→Kernel (Joint n A)) (t r : ℕ) (hβ : ∀j,j<t→0≤β j)
    (loc : ∀j,j<t→Environment.bounded (K j) r)
    (inv : ∀j,j<t→Environment.stable F (β j) π (K j)) :
    Environment.scheduleHit F (Workspace.joint n (fun _=>π)) (window K 0 t) ≤
      ((punctured z r).card:ℝ)/(2:ℝ)^n * ∑j∈Finset.range t,multiplier F β j := by
  simpa only [one_mul] using schedule_at F z one β π hπ norm 1 zero_le_one _
    (fun u=>mul_nonneg ((Locality.distribution n).1 _) (hπ u.2))
    (Workspace.reference_prepared n π) K t r hβ loc inv

end
end PhysicalPnp.DetectorPlacement.DrivenJoint
