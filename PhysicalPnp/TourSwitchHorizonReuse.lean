import PhysicalPnp.TourSwitchHorizon
import PhysicalPnp.TourSwitchLaneDialogue
import PhysicalPnp.TourSwitchLaneRoundTrips

/-! The area assumption applies to the message register, whose full classical
alphabet has size 2^h. Both parties retain their own graph halves. A public
schedule reuses the register for t one-way transfers and exposes the specified
transcript. No duration is assigned to a transfer. -/
namespace PhysicalPnp.TourSwitchHorizonReuse

open TourSwitchLaneDialogue (Mask leftHalf rightHalf hasTour)

/-- The same log-dimension cap as the single-use model, now on a register
which can be loaded and transmitted repeatedly. -/
def Fits (h : ℕ) (area ellSq : ℝ) : Prop :=
  Real.log ((2 : ℝ)^h) ≤ area/(4*ellSq)

theorem fits_iff (h : ℕ) {area ellSq : ℝ} (hp : 0<ellSq) :
    Fits h area ellSq ↔ 4*ellSq*(h : ℝ)*Real.log 2 ≤ area := by
  rw [Fits,Real.log_pow,le_div_iff₀ (show 0<4*ellSq by positivity)]
  rw [show (h:ℝ)*Real.log 2*(4*ellSq)=4*ellSq*h*Real.log 2 by ring]

/-- The graph has three lanes for each of its m+1 independent disjointness
bits. The right party may use its whole local file in making the decision.
Transcript equality must be preserved upon interchanging the two right inputs. -/
theorem packets_area (record : Word → Word → Fin t → Mask h)
    (read : Word → (Fin t → Mask h) → Bool)
    (rect : ∀ {a b c d}, record a b=record c d → record a d=record a b)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      read (rightHalf y) (record (leftHalf x) (rightHalf y))=true ↔ hasTour x y)
    {area ellSq : ℝ} (hp : 0<ellSq) (cap : Fits h area ellSq) :
    4*ellSq*((m+1 : ℕ) : ℝ)*Real.log 2 ≤ (t : ℝ)*area := by
  have count : ((m+1 : ℕ) : ℝ) ≤ (h : ℝ)*t := by
    exact_mod_cast TourSwitchLaneDialogue.raw_packets record read rect correct
  have unit : 0≤4*ellSq*Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ (t : ℝ)*(4*ellSq*(h : ℝ)*Real.log 2) := by
      convert mul_le_mul_of_nonneg_left count unit using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((fits_iff h hp).1 cap) t.cast_nonneg

/-- At this register area, the existing executable 100-lane protocol sends
two seven-bit lane numbers per round and decides the raw graph in 100 rounds. -/
theorem hundred {ellSq : ℝ} (hp : 0<ellSq) :
    Fits 7 (4*ellSq*7*Real.log 2) ellSq ∧
    ∀ p r : TourSwitchLaneChannel.LanePerm 100,
      let report := TourSwitchLaneRoundTrips.packetReader 99 7 (by decide)
        (TourSwitchLaneChannel.half 0 p) (TourSwitchLaneChannel.half 1 r)
      (report.1=true ↔ TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix 200
        (TourSwitchLaneChannel.file p r))) ∧ report.2=200 := by
  constructor
  · exact (fits_iff 7 hp).2 (by norm_num)
  · intro p r
    obtain ⟨decision,transfers⟩ := TourSwitchLaneRoundTrips.hundred p r
    exact ⟨decision.trans (TourSwitchLaneChannel.file_tour p r).symm,transfers⟩

end PhysicalPnp.TourSwitchHorizonReuse
