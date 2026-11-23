import PhysicalPnp.WarmPartitionTrials
import PhysicalPnp.WarmCoinSamplerPrefix

/-! An executable relative estimate of a strictly positive partition sum
from numbered unit bonds and a finite uniform binary tape. -/

namespace PhysicalPnp.WarmPartitionAlgorithm

open WarmPartitionEstimate (resolution z)
open WarmPartitionTrials (shots count)
open WarmCoinSamplerPrefix (row rowBits tapeCap)

abbrev Tape (d k : ℕ) := (i : Fin d) → Fin (shots d k) → Fin (rowBits d k i) → Bool

def run (G : SignedCut.Network (Fin d) (Fin m)) (k : ℕ) (tape : Tape d k) :=
  WarmPartitionTrials.report (SignedCut.energy G) (row G k) k tape

theorem confidence (G : SignedCut.Network (Fin d) (Fin m)) (simple : WarmIsingInfluence.Simple G)
    (degree : ∀ v, (GibbsPatterns.neighbors G v).card ≤ 4) (k : ℕ) :
    let Z := Gibbs.partition (SignedCut.energy G) z
    let f := 1 + 1/((k:ℚ)+1)
    WarmCoinSampler.mean (fun tape => if Z ≤ f * run G k tape ∧ run G k tape ≤ f * Z
      then (0:ℝ) else 1) ≤ 1/3 :=
  WarmPartitionTrials.failure _ (WarmPartitionEstimate.bounded_network G degree) k _
    (WarmCoinSamplerPrefix.row_accuracy G simple degree k)

def bits (d k : ℕ) := ∑ i : Fin d, shots d k * rowBits d k i

theorem tape_card (d k : ℕ) : Fintype.card (Tape d k) = 2^(bits d k) := by
  simp only [Tape, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    bits, Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm (rowBits d k _)]
  rw [Finset.prod_pow_eq_pow_sum]

theorem bit_bound (d k : ℕ) : bits d k ≤ d * shots d k * tapeCap d k := by
  calc
    bits d k ≤ ∑ _ : Fin d, shots d k * tapeCap d k := Finset.sum_le_sum (fun i _ =>
      Nat.mul_le_mul_left _ (WarmCoinSamplerPrefix.row_bits_bound d k i))
    _ = _ := by simp [Nat.mul_assoc]

theorem count_le {A : Type*} (flag : A → Bool) (t : ℕ) (tape : Fin t → A) : count flag t tape ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := ih (Fin.tail tape)
    rw [count]
    split <;> omega

def integers (G : SignedCut.Network (Fin d) (Fin m)) (k : ℕ) (tape : Tape d k) : ℕ × ℕ :=
  let e := SignedCut.energy G (fun _ => false)
  (3^e * (shots d k)^d, 4^e * ∏ i, count (row G k i) (shots d k) (tape i))

/-- Includes a zero observed count. The rational estimator then returns zero. -/
theorem integer_readout (G : SignedCut.Network (Fin d) (Fin m)) (k : ℕ) (tape : Tape d k) :
    run G k tape = ((integers G k tape).1 : ℚ) / (integers G k tape).2 := by
  simp only [run, WarmPartitionTrials.report, WarmPartitionEstimate.estimate, WarmPartitionTrials.frequency,
    integers, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, z, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
  ring

theorem integer_bound (G : SignedCut.Network (Fin d) (Fin m)) (k : ℕ) (tape : Tape d k) :
    let width := 2*m + FixedBathTickets.bits (shots d k) * d
    (integers G k tape).1 ≤ 2^width ∧ (integers G k tape).2 ≤ 2^width := by
  let e := SignedCut.energy G (fun _ => false)
  have cap : e ≤ m := by
    change ∑ j, SignedCut.cost G (fun _ => false) j ≤ m
    calc
      _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun j _ => by
        unfold SignedCut.cost IsingSignedPatch.edgeCost HotChain.mismatch
        split_ifs <;> omega
      _ = _ := by simp
  have four : 4^e ≤ (2:ℕ)^(2*m) := by rw [pow_mul]; exact Nat.pow_le_pow_right (by decide) cap
  have three := (Nat.pow_le_pow_left (by decide : 3≤4) e).trans four
  have high : (shots d k)^d ≤ (2:ℕ)^(FixedBathTickets.bits (shots d k)*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (FixedBathTickets.fits _) d
  have hits : (∏ i, count (row G k i) (shots d k) (tape i)) ≤ (shots d k)^d := by
    simpa using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => count_le (row G k i) (shots d k) (tape i))
  dsimp only [integers]
  rw [pow_add]
  exact ⟨Nat.mul_le_mul three high, Nat.mul_le_mul four (hits.trans high)⟩

theorem empty (G : SignedCut.Network (Fin 0) (Fin m)) (k : ℕ) (tape : Tape 0 k) :
    run G k tape = 1 ∧ bits 0 k = 0 := by
  haveI : IsEmpty (Fin m) := ⟨fun e => Fin.elim0 (G.left e)⟩
  simp [run, WarmPartitionTrials.report, WarmPartitionEstimate.estimate, SignedCut.energy, bits]

end PhysicalPnp.WarmPartitionAlgorithm
