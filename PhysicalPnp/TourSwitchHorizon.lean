import PhysicalPnp.TourSwitchLaneQuantum
import PhysicalPnp.TourSwitchLanePublicCoins
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Consequences of assuming a horizon bound on the log dimension of the
entire one-way message register. The Planck area and the surface area are
positive-area units; entropy is measured in nats. Sufficiency concerns
abstract channels allowed by that budget. -/
namespace PhysicalPnp.TourSwitchHorizon

open QuantumSearchMixedAdvice (Density)
open FixedSearchFingerprint (Effect)
open TourSwitchLaneQuantum (ExactFiles)

theorem exact_area {k : ℕ} (hk : 2≤k) {area planckArea : ℝ} (hp : 0<planckArea) :
    (∃ d : ℕ, Real.log (d : ℝ) ≤ area/(4*planckArea) ∧
      ∃ (s : Word → Density (Fin d)) (r : Word → Effect (Fin d)), ExactFiles k s r) ↔
    Real.log (k.factorial : ℝ)*(4*planckArea) ≤ area := by
  rw [← le_div_iff₀ (show 0<4*planckArea by positivity)]
  constructor
  · rintro ⟨d,cap,s,r,correct⟩
    have enough : k.factorial≤d := by simpa using (TourSwitchLaneQuantum.raw_mixed_iff hk).1 ⟨s,r,correct⟩
    exact (Real.log_le_log (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast enough)).trans cap
  · intro cap
    exact ⟨k.factorial,cap,(TourSwitchLaneQuantum.raw_mixed_iff hk).2 (by simp)⟩

theorem hundred_qubit_area {area planckArea : ℝ} (hp : 0<planckArea) :
    (∃ h : ℕ, (h : ℝ)*Real.log 2 ≤ area/(4*planckArea) ∧
      ∃ (s : Word → Density (Fin h → Bool)) (r : Word → Effect (Fin h → Bool)), ExactFiles 100 s r) ↔
    (525*Real.log 2)*(4*planckArea) ≤ area := by
  rw [← le_div_iff₀ (show 0<4*planckArea by positivity)]
  have bits (h : ℕ) : (∃ (s : Word → Density (Fin h → Bool)) (r : Word → Effect (Fin h → Bool)), ExactFiles 100 s r) ↔ 525≤h := by
    rw [TourSwitchLaneQuantum.raw_mixed_iff (by decide)]
    simpa using ((TourSwitchLaneChannel.bits_iff (by decide : 2≤100) h).symm.trans (TourSwitchLaneChannel.hundred_bits h))
  constructor
  · rintro ⟨h,cap,run⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (bits h).1 run) (Real.log_nonneg (by norm_num))).trans cap
  · intro cap
    exact ⟨525,cap,(bits 525).2 le_rfl⟩

theorem noisy_area {S Γ : Type*} [Fintype S] [Nonempty S] [Fintype Γ] (t : ℕ)
    (s : S → Word → Γ) (r : S → Γ → Word → Bool) (works : TourSwitchLaneIndex.Good t s r)
    {area planckArea : ℝ} (hp : 0<planckArea) (cap : Real.log (Fintype.card Γ) ≤ area/(4*planckArea)) :
    (((t+1 : ℕ) : ℝ)*Real.log (32/27))*(4*planckArea) ≤ area := by
  letI : Nonempty Γ := ⟨s (Classical.ofNonempty : S) []⟩
  have count : (32 : ℝ)^(t+1) ≤ (Fintype.card Γ : ℝ)*27^(t+1) := by
    exact_mod_cast TourSwitchLaneIndex.noisy_alphabet t s r works
  have pos : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Γ))
  have logBound := Real.log_le_log (by positivity : 0 < (32:ℝ)^(t+1)) count
  rw [Real.log_mul pos.ne' (by positivity),Real.log_pow,Real.log_pow] at logBound
  rw [← le_div_iff₀ (show 0<4*planckArea by positivity), Real.log_div (by norm_num) (by norm_num)]
  exact (by linarith : (((t+1 : ℕ) : ℝ)*(Real.log 32-Real.log 27)) ≤ Real.log (Fintype.card Γ)).trans cap

end PhysicalPnp.TourSwitchHorizon
