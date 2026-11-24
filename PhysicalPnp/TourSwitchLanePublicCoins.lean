import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.TourSwitchLaneNoisy

/-! A bounded-error one-way lower bound on the actual half-word interface.
The seed is finite, uniform, nonempty, independent of the inputs, and shared.
All local computation may depend on it. -/
namespace PhysicalPnp.TourSwitchLaneIndex

open TourSwitchLaneChannel (LanePerm half direct)
open TourSwitchLaneNoisy (correctSeeds)
variable {S Γ : Type*} [Fintype S] [Nonempty S] [Fintype Γ]

abbrev indexedLanes (t : ℕ) := 3*(3*(t+1))

def Good (t : ℕ) (send : S → Word → Γ) (read : S → Γ → Word → Bool) : Prop :=
  ∀ p r : LanePerm (indexedLanes t), 2*Fintype.card S ≤
    3*(Finset.univ.filter fun s : S =>
      read s (send s (half 0 p)) (half 1 r) = (direct p r).value).card

theorem direct_bit (x : Bits m) (j : Block m) : (direct (sender x) (suffix j)).value = !(x j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true']
  exact (TourSwitchLaneChannel.direct_exact _ (sender x) (suffix j)).trans
    ((TourSwitchLaneChannel.file_tour _ _).symm.trans (raw_index x j))

private def tx (t : ℕ) (send : S → Word → Γ) (s : S) (x : Bits (3*t+2)) :=
  send s (half 0 (sender x))

private def rx (t : ℕ) (read : S → Γ → Word → Bool) (s : S) (g : Γ) (i : Block (3*t+2)) :=
  !read s g (half 1 (suffix i))

omit [Nonempty S] [Fintype Γ] in
private theorem correct (t : ℕ) (send : S → Word → Γ) (read : S → Γ → Word → Bool)
    (works : Good t send read) (x : Bits (3*t+2)) (i : Block (3*t+2)) :
    2*Fintype.card S ≤ 3*correctSeeds (tx t send) (rx t read) x i := by
  have h := works (sender x) (suffix i)
  rw [direct_bit] at h
  have equal : ∀ a b : Bool, ((!a)=b) ↔ a=(!b) := by decide
  simpa only [correctSeeds,tx,rx,equal] using h

theorem noisy_alphabet (t : ℕ) (send : S → Word → Γ) (read : S → Γ → Word → Bool)
    (works : Good t send read) : 32^(t+1) ≤ Fintype.card Γ * 27^(t+1) :=
  TourSwitchLaneNoisy.alphabet_lower (t+1) (tx t send) (rx t read) (correct t send read works)

/-- A one-third-error reader needs at least one message bit per 45 lanes
in this explicit family, even with public coins and unrestricted local work. -/
theorem noisy_bits (t h : ℕ) (send : S → Word → Fin h → Bool)
    (read : S → (Fin h → Bool) → Word → Bool) (works : Good t send read) : t+1 ≤ 5*h :=
  TourSwitchLaneNoisy.bit_lower (t+1) h (tx t send) (rx t read) (correct t send read works)

end PhysicalPnp.TourSwitchLaneIndex
