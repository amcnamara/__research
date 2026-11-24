import PhysicalPnp.DetectorPlacementDriven
import PhysicalPnp.DetectorPlacementLocality

/-! For a varying inverse temperature, compare the Gibbs weights relative to
the energy of the initial beacon layouts. Every allowed surviving layout has
energy between that level and one. Each prefix of the schedule therefore
pays only for increases of inverse temperature up to that prefix. -/
namespace PhysicalPnp.DetectorPlacement.Driven

open Std.Sat Cooling Neighborhood GibbsBarrier
open DetectorPlacementDriven (killed window)
open scoped BigOperators
noncomputable section

/-- Positive variation before update j. A change beyond the horizon has no cost. -/
def variation (β : ℕ→ℝ) (j : ℕ) := ∑i∈Finset.range j,max (β (i+1)-β i) 0

/-- Energy span of the allowed non-ground sector above the beacon energy. -/
def width (F : CNF (Fin n)) : ℝ := 1-1/(padded F).length

def multiplier (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) := Real.exp (width F*variation β j)

/-- Relative Gibbs weight with the beacon energy used as the zero of energy. -/
def shifted (F : CNF (Fin n)) (b : ℝ) (S : Pattern n) := Locality.weight F b S/factor F b

def envelope (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) (S : Pattern n) :=
  (multiplier F β j/(2:ℝ)^n)*shifted F (β j) S

theorem shifted_eq (F : CNF (Fin n)) (b : ℝ) (S : Pattern n) :
    shifted F b S = if S.card≤n+1 then
      Real.exp (-b*(Trap.energy F S-1/(padded F).length)) else 0 := by
  by_cases ok : S.card≤n+1
  · simp only [shifted,Locality.weight,Balance.weight,if_pos ok,factor]
    rw [←Real.exp_sub]; congr 1; ring
  · simp [shifted,Locality.weight,Balance.weight,ok]

theorem level_bounds (F : CNF (Fin n)) (S : Pattern n) (valid : S.card≤n+1)
    (outside : S∉ground F) :
    0≤Trap.energy F S-1/(padded F).length ∧ Trap.energy F S-1/(padded F).length≤width F := by
  have hm : 0<((padded F).length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil F)
  have positive : 1≤loss F S := by
    apply Nat.one_le_iff_ne_zero.mpr; intro zero; apply outside
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩,zero⟩
  have hi : loss F S≤(padded F).length := List.length_filter_le ..
  have lower : (1:ℝ)/(padded F).length≤(loss F S:ℝ)/(padded F).length :=
    div_le_div_of_nonneg_right (by exact_mod_cast positive) hm.le
  have upper : (loss F S:ℝ)/(padded F).length≤1 := (div_le_one hm).mpr (by exact_mod_cast hi)
  exact ⟨sub_nonneg.mpr lower, sub_le_sub_right upper _⟩

theorem handoff (F : CNF (Fin n)) (b c : ℝ) (S : Pattern n) (out : S∉ground F) :
    shifted F b S ≤ Real.exp (width F*max (c-b) 0)*shifted F c S := by
  rw [shifted_eq,shifted_eq]
  by_cases ok : S.card≤n+1
  · rw [if_pos ok,if_pos ok,←Real.exp_add,Real.exp_le_exp]
    have h := level_bounds F S ok out
    have a := mul_le_mul_of_nonneg_right (le_max_left (c-b) 0) h.1
    have bnd := mul_le_mul_of_nonneg_left h.2 (le_max_right (c-b) 0)
    nlinarith only [a,bnd]
  · simp [ok]

theorem multiplier_succ (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) :
    multiplier F β (j+1)=multiplier F β j*Real.exp (width F*max (β (j+1)-β j) 0) := by
  rw [multiplier,multiplier,variation,Finset.sum_range_succ,mul_add,Real.exp_add]; rfl

theorem envelope_handoff (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) (S : Pattern n) (out : S∉ground F) :
    envelope F β j S≤envelope F β (j+1) S := by
  have h:=mul_le_mul_of_nonneg_left (handoff F (β j) (β (j+1)) S out)
    (show 0≤multiplier F β j/(2:ℝ)^n by unfold multiplier; positivity)
  calc
    _ ≤ _ := h
    _ = _ := by rw [envelope,multiplier_succ]; ring

private theorem envelope_scale (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) (S : Pattern n) :
    envelope F β j S = (multiplier F β j/(2:ℝ)^n/factor F (β j))*Locality.weight F (β j) S := by
  unfold envelope shifted; ring

theorem envelope_stable (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) (K : Kernel (Pattern n))
    (inv : Locality.stable F (β j) K) : Subinvariant K (envelope F β j) := by
  intro y
  have pos : 0<factor F (β j) := Real.exp_pos _
  have c := mul_le_mul_of_nonneg_left (inv y)
    (show 0≤multiplier F β j/(2:ℝ)^n/factor F (β j) by unfold multiplier; positivity)
  simpa only [envelope_scale,mul_assoc,Finset.mul_sum] using c

private theorem envelope_nonneg (F : CNF (Fin n)) (β : ℕ→ℝ) (j : ℕ) (S : Pattern n) :
    0≤envelope F β j S := by
  have h := Locality.nonnegative_weight F (β j) S
  unfold envelope multiplier shifted factor; positivity

/-- At every tick the kernel need only subpreserve that tick's Gibbs weights.
The detector starts uniformly over beacon signs. The bound uses the
punctured visible neighborhood and the positive variation of each actual
temperature prefix. -/
theorem schedule_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (K : ℕ→Kernel (Pattern n)) (t r : ℕ)
    (hβ : ∀j,j<t→0≤β j)
    (localMoves : ∀j,j<t→Locality.bounded (K j) r)
    (stable : ∀j,j<t→Locality.stable F (β j) (K j)) :
    Locality.scheduleHit F (window K 0 t) ≤
      ((punctured z r).card:ℝ)/(2:ℝ)^n * ∑j∈Finset.range t,multiplier F β j := by
  let goal (S : Pattern n) := S∈ground F
  let B:=punctured z r
  have cut (j) (hj : j<t) : DetectorPlacementGateway.Boundary (K j) goal B := by
    intro S T outside found hop
    have atZ : T=z := Finset.mem_singleton.mp (one ▸ found)
    subst T
    have ne : S≠z := fun eq=>outside (by simp [goal,one,eq])
    exact Finset.mem_erase.mpr ⟨ne,(mem_ball ..).mpr (localMoves j hj _ _ hop)⟩
  have base (S : Pattern n) : Locality.start n S≤envelope F β 0 S := by
    rw [envelope_scale,show multiplier F β 0=1 by simp [multiplier,variation],div_div]
    exact Locality.warm F (β 0) S
  have transfer (j) (hj : j+1<t) (S : Pattern n) (out : ¬goal S) :
      killed (K j) goal (envelope F β j) S ≤ envelope F β (j+1) S :=
    (DetectorPlacementDriven.killed_le _ _ _ (envelope_nonneg F β j)
      (envelope_stable F β j _ (stable j (by omega))) S).trans (envelope_handoff F β j S out)
  have measure := DetectorPlacementDriven.prefix_flow goal B (Locality.start n)
    (Locality.zero_start F) K (envelope F β) t (fun _ S _=>base S) transfer cut
  have bound (j) (hj : j<t) : DetectorPlacementGateway.cutFlow (K j) (envelope F β j) goal B ≤
      ((punctured z r).card:ℝ)/(2:ℝ)^n*multiplier F β j := by
    apply (DetectorPlacementGateway.flow_le _ _ (envelope_nonneg F β j) _ B).trans
    have cap (S) (mem : S∈B) : shifted F (β j) S≤1 := by
      apply (div_le_one (Real.exp_pos _)).mpr
      apply Locality.weight_bound F (β j) (hβ j hj)
      rw [one,Finset.mem_singleton]
      exact (Finset.mem_erase.mp mem).1
    calc
      _ ≤ ∑ S∈B,multiplier F β j/(2:ℝ)^n := by
        apply Finset.sum_le_sum; intro S mem
        exact mul_le_of_le_one_right (by unfold multiplier; positivity) (cap S mem)
      _ = _ := by simp [B]; ring
  exact measure.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j mem=>bound j (Finset.mem_range.mp mem)))

theorem variation_mono (β : ℕ→ℝ) : Monotone (variation β) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [variation,variation,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_right _ _)

theorem width_nonneg (F : CNF (Fin n)) : 0≤width F := by
  have hm : (1:ℝ)≤(padded F).length := by
    exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil F)
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm)

/-- Bounding all prefix costs by the one at the last actual update gives a
single variation parameter. This is valid for the empty schedule as well. -/
theorem total_bound (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (K : ℕ→Kernel (Pattern n)) (t r : ℕ)
    (hβ : ∀j,j<t→0≤β j) (localMoves : ∀j,j<t→Locality.bounded (K j) r)
    (stable : ∀j,j<t→Locality.stable F (β j) (K j)) :
    Locality.scheduleHit F (window K 0 t) ≤
      ((t:ℝ)*(((punctured z r).card:ℝ)/(2:ℝ)^n))*multiplier F β (t-1) := by
  have growth : Monotone (multiplier F β) := fun _ _ h=>Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (variation_mono β h) (width_nonneg F))
  have cap := Finset.sum_le_sum (s:=Finset.range t) (g:=fun _=>multiplier F β (t-1))
    (fun j hj=>growth (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
  have hit := schedule_at F z one β K t r hβ localMoves stable
  apply hit.trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by simp; ring

/-- Positive hit probability forces enough inverse-temperature variation to
cover the deficit between that probability and the fixed-temperature
boundary count. The logarithm is only taken at a strictly positive argument. -/
theorem required_variation (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (K : ℕ→Kernel (Pattern n)) (t r : ℕ)
    (hβ : ∀j,j<t→0≤β j) (localMoves : ∀j,j<t→Locality.bounded (K j) r)
    (stable : ∀j,j<t→Locality.stable F (β j) (K j))
    (p : ℝ) (hp : 0<p) (success : p≤Locality.scheduleHit F (window K 0 t)) :
    Real.log (p / ((t:ℝ)*(((punctured z r).card:ℝ)/(2:ℝ)^n))) ≤ width F*variation β (t-1) := by
  have paid := success.trans (total_bound F z one β K t r hβ localMoves stable)
  have rate := pos_of_mul_pos_left (lt_of_lt_of_le hp paid) (Real.exp_pos _).le
  have ratio : p / ((t:ℝ)*(((punctured z r).card:ℝ)/(2:ℝ)^n)) ≤ multiplier F β (t-1) :=
    (div_le_iff₀ rate).mpr (by simpa only [mul_comm (multiplier F β (t-1))] using paid)
  exact (Real.log_le_log (div_pos hp rate) ratio).trans_eq (Real.log_exp _)

theorem no_cooling (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℕ→ℝ) (K : ℕ→Kernel (Pattern n)) (t r : ℕ)
    (down : Antitone β) (hβ : ∀j,j<t→0≤β j)
    (localMoves : ∀j,j<t→Locality.bounded (K j) r)
    (stable : ∀j,j<t→Locality.stable F (β j) (K j)) :
    Locality.scheduleHit F (window K 0 t) ≤ (t:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  have zero (i : ℕ) : max (β (i+1)-β i) 0=0 := max_eq_right (sub_nonpos.mpr (down (Nat.le_succ i)))
  have h := schedule_at F z one β K t r hβ localMoves stable
  simpa [multiplier,variation,zero,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using h

end
end PhysicalPnp.DetectorPlacement.Driven
