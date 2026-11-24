import PhysicalPnp.TourSwitchClauseFrequency
import PhysicalPnp.PermutationPrimitiveProjection

/-! Apply the forward-window projector to the single conserved-control
device. Its time windows have polynomial total length; an accepting
outcome for a localized initial site has an independently computed weight. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat PermutationPrimitiveWave
noncomputable section

def filterLine (F : CNF (Fin n)) := PermutationPrimitiveWave.sweep (device F) (line F) (D F) (D F)
def windowSlots (F : CNF (Fin n)) := duration (D F) (D F)

private theorem dpos (F : CNF (Fin n)) : 0<D F :=
  lt_of_lt_of_le (by decide : 0<2) (site_count_two F)

theorem filter_projects (F : CNF (Fin n)) : LinearMap.IsProj (lineSpace F) (filterLine F) := by
  apply sweep_projector _ _ _ (dpos F) (primitive_tone _ (dpos F))
  simpa only [site_card] using controlled_periods (program (slots F) F)

theorem filter_trace (F : CNF (Fin n)) : LinearMap.trace ℂ _ (filterLine F)=((models F).card:ℂ) :=
  projector_trace F _ (filter_projects F)

theorem filter_orthogonal (F : CNF (Fin n)) (g f : Register F→ℂ) (wave : g∈lineSpace F) :
    correlation g (f-filterLine F f)=0 :=
  residual_orthogonal _ _ ((primitive_tone _ (dpos F)).norm'_eq_one (dpos F).ne') _ (dpos F) g f wave

theorem raw_window_slots (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    windowSlots p.formula≤8*(w.length+1)^6 := by
  have bound:= (raw_sizes w p parsed).2.1
  apply (duration_le _ _ le_rfl).trans
  calc D p.formula*(D p.formula)^2 = (D p.formula)^3 := by ring
       _ ≤ (2*(w.length+1)^2)^3 := Nat.pow_le_pow_left bound _
       _ = _ := by ring

theorem basis_bits (F : CNF (Fin n)) (b : ℕ) :
    Fintype.card (Register F)≤2^b ↔ n+Nat.clog 2 (D F)≤b := by
  rw [register_card]
  have positive : 0<(2:ℕ)^n := by positivity
  constructor
  · intro fits
    have fitn : n≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
      ((Nat.le_mul_of_pos_right _ (dpos F)).trans fits)
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le fitn
    rw [pow_add] at fits
    exact Nat.add_le_add_left ((Nat.le_pow_iff_clog_le (by decide : 1<2)).1
      (Nat.le_of_mul_le_mul_left fits positive)) _
  · intro bits
    have count := Nat.pow_le_pow_right (by decide : 0<2) bits
    rw [pow_add] at count
    exact (Nat.mul_le_mul_left _ ((Nat.le_pow_iff_clog_le (by decide : 1<2)).2 le_rfl)).trans count

def localizedState (F : CNF (Fin n)) (base : Site (slots F) F.length) (amps : (Fin n→Bool)→ℂ)
    (v : Register F) := if v.2=base then amps v.1 else 0

theorem localized_amplitude (F : CNF (Fin n)) (base : Site (slots F) F.length)
    (amps : (Fin n→Bool)→ℂ) (a : Fin n→Bool) (x : Site (slots F) F.length) :
    ‖filterLine F (localizedState F base amps) (a,x)‖ =
      if F.eval a then ‖amps a‖/(D F:ℝ) else 0 := by
  let q:=program (slots F) F
  let f:=localizedState F base amps
  let z:=line F
  let d:=D F
  have step:=congrFun (sector_sweep q z d d f a) x
  change ‖PermutationPrimitiveWave.sweep (controlled q) z d d f (a,x)‖=_
  rw [step]
  cases ok : F.eval a with
  | true =>
    have live := (full_cycle_iff F a).2 ok
    have prim : IsPrimitiveRoot z (Fintype.card (Site (slots F) F.length)) := by
      rw [site_card]; exact primitive_tone _ (dpos F)
    have small:=single_sweep (q a) z Fintype.card_pos prim live (fun v=>f (a,v)) (d-1)
    rw [site_card] at small
    have back : d-1+1=d := Nat.sub_add_cancel (dpos F)
    rw [back] at small
    rw [small]
    simpa only [if_true,site_card] using localized (q a) z base (amps a) prim live x
  | false =>
    have off : ¬(q a).IsCycleOn Set.univ := fun h=>by rw [(full_cycle_iff F a).1 h] at ok; contradiction
    have g := (filter_projects F).1 f
    have localWave : IsWave (q a) z (fun v=>filterLine F f (a,v)) := fun v=>g (a,v)
    have zero : filterLine F f (a,x)=0 := by
      apply Classical.byContradiction
      intro nz
      apply off
      apply cycle_of_present (q a) z (by rw [site_card]; exact primitive_tone _ (dpos F))
      exact ⟨_,⟨x,nz⟩,localWave⟩
    rw [←step]
    change ‖filterLine F f (a,x)‖=0
    rw [zero,norm_zero]

theorem localized_weight (F : CNF (Fin n)) (base : Site (slots F) F.length)
    (amps : (Fin n→Bool)→ℂ) :
    (∑v,‖filterLine F (localizedState F base amps) v‖^2) =
      (∑a∈models F,‖amps a‖^2)/(D F:ℝ) := by
  have positive : (0:ℝ)<D F := by exact_mod_cast dpos F
  rw [Fintype.sum_prod_type]
  simp_rw [localized_amplitude]
  rw [Finset.sum_div]
  rw [models,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  cases ok : F.eval a
  · simp [ok]
  · simp [ok,site_card,nsmul_eq_mul]
    field_simp
    ring

end
end PhysicalPnp.TourSwitchClauseRouter
