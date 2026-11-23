import PhysicalPnp.WarmCoinSamplerPrefixGibbs
import PhysicalPnp.WarmScanCouplingPinned

/-! An actual finite Boolean experiment for each sequential zero-pin
occupation. Both convergence error and finite-bit simulation error are
charged before any repetitions are used to estimate its mean. -/
namespace PhysicalPnp.WarmCoinSamplerPrefix

open WarmIsingInfluence (Free Simple pinnedEnergy)
open WarmPartitionEstimate (resolution probabilities)
open WarmCoinSampler (mean slots fromRecords)
open WarmScanCoupling (budget)
open ThermalPinning (Bits)

def quality (d k : ℕ) := FixedBathTickets.bits (4*resolution d k)
def width {d : ℕ} (i : Fin d) := (pins i)ᶜ.card
def rowSteps (d k : ℕ) (i : Fin d) := budget (width i) (quality d k)
def rowBits (d k : ℕ) (i : Fin d) := slots (width i) (rowSteps d k i) (quality d k)

/-- Start each chain at the all-zero free assignment and measure whether
site i is zero. Sites preceding i are fixed to zero throughout. -/
def row {d m : ℕ} (G : SignedCut.Network (Fin d) (Fin m)) (k : ℕ) (i : Fin d)
    (u : Fin (rowBits d k i)→Bool) : Bool :=
  !(fromRecords G (pins i) (fun _=>false) (rowSteps d k i) (quality d k) (fun _=>false) u (target i))

theorem width_card {d : ℕ} (i : Fin d) : Fintype.card (Free (pins i))=width i := by
  simpa only [Fintype.card_fin,width] using (Fintype.card_congr (WarmCoinSampler.numbering (pins i))).symm

theorem width_le {d : ℕ} (i : Fin d) : width i≤d := by simpa [width] using Finset.card_le_univ (pins i)ᶜ

private theorem round_and_mix (d k : ℕ) : 2*(1/2:ℝ)^quality d k≤1/(2*(resolution d k:ℝ)) := by
  have enough : 4*(resolution d k:ℝ)≤2^quality d k := by exact_mod_cast FixedBathTickets.fits (4*resolution d k)
  have pos : 0<(resolution d k:ℝ) := by exact_mod_cast WarmPartitionEstimate.resolution_pos d k
  rw [one_div_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The finite fair-bit observable meets the error budget for one row of
the partition estimator. This holds for every simple degree-four signed graph. -/
theorem row_accuracy {d m : ℕ} (G : SignedCut.Network (Fin d) (Fin m)) (simple : Simple G)
    (degree : ∀v,(GibbsPatterns.neighbors G v).card≤4) (k : ℕ) (i : Fin d) :
    |mean (fun u => if row G k i u then (1:ℝ) else 0)-(probabilities d (SignedCut.energy G) i:ℝ)|≤
      1/(2*(resolution d k:ℝ)) := by
  let fixed : Fin d→Bool := fun _=>false
  let start : Free (pins i)→Bool := fun _=>false
  let event (s : Free (pins i)→Bool) := s (target i)=false
  let E := pinnedEnergy G (pins i) fixed
  let chain := WarmScanCoupling.scan E (z:=3/4) (by norm_num)
  let middle := RandomScanLaws.atTime chain (rowSteps d k i) (GibbsBarrier.mark event) start
  have finiteBits := WarmCoinSampler.records_event G (pins i) fixed (fun v=>degree v.val)
    (rowSteps d k i) (quality d k) event start
  have score (u : Fin (rowBits d k i)→Bool) :
      GibbsBarrier.mark event (fromRecords G (pins i) fixed (rowSteps d k i) (quality d k) start u)=
      if row G k i u then (1:ℝ) else 0 := by
    simp only [GibbsBarrier.mark,event,row,fixed,start,Bool.not_eq_true']
  simp only [score] at finiteBits
  change |mean (fun u=>if row G k i u then (1:ℝ) else 0)-middle|≤_ at finiteBits
  have mixed := WarmScanCoupling.pinned_event G simple degree (pins i) fixed (quality d k) event start
  dsimp only at mixed
  rw [width_card] at mixed
  change |middle - GibbsPatterns.probability E (3/4:ℝ) event|≤_ at mixed
  have exactValue : GibbsPatterns.probability E (3/4:ℝ) event=(probabilities d (SignedCut.energy G) i:ℝ) := gibbs_row ..
  rw [exactValue] at mixed
  apply le_trans (abs_sub_le _ middle _)
  exact (add_le_add finiteBits mixed).trans (by simpa only [two_mul] using round_and_mix d k)

/-- A common polynomial bound for all of the unequal-width row tapes. -/
def tapeCap (d k : ℕ) :=
  let h := 4*resolution d k
  let t := 7*d*(d+h)
  t*((t+1+h)*(d+21))

theorem row_bits_bound (d k : ℕ) (i : Fin d) : rowBits d k i≤tapeCap d k := by
  have logle (a : ℕ) : FixedBathTickets.bits a≤a :=
    (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  let h := 4*resolution d k
  let t := 7*d*(d+h)
  have hp : quality d k≤h := logle _
  have count := width_le i
  have time : rowSteps d k i≤t := (WarmScanCoupling.budget_polynomial _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ count) (Nat.add_le_add count hp))
  apply (WarmCoinSampler.slots_le _ _ _).trans
  exact Nat.mul_le_mul time (Nat.mul_le_mul
    (Nat.add_le_add ((logle _).trans (Nat.add_le_add_right time 1)) hp)
    (Nat.add_le_add_right ((logle _).trans count) 21))

/-- With no vertices there are no rows and the zero-bond partition equals one. -/
theorem empty_graph {m : ℕ} (G : SignedCut.Network (Fin 0) (Fin m)) :
    Gibbs.partition (SignedCut.energy G) WarmPartitionEstimate.z = 1 ∧ (∀ _ : Fin 0, False) := by
  haveI : IsEmpty (Fin m) := ⟨fun e=>Fin.elim0 (G.left e)⟩
  exact ⟨by simp [Gibbs.partition,SignedCut.energy],Fin.elim0⟩

end PhysicalPnp.WarmCoinSamplerPrefix
