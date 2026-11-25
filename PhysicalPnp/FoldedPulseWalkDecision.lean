import PhysicalPnp.FoldedPulseWalkSearch
import PhysicalPnp.FoldedPulseGroundDecision

/-! Ordinary binary input, succinct time horizon, and a constant-error
readout of the fair position walk. The underlying random process is finite. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Waiting

open RobustWitness (Formula load)
open scoped BigOperators

def horizon (n : ℕ) := (4^n)^2

theorem horizon_bits (n : ℕ) : (horizon n).size=4*n+1 := by
  have exp : horizon n = 2^(4*n) := by
    unfold horizon
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    congr 1
    ring
  rw [exp,Nat.size_pow]

private theorem no_peak (F : Formula n) (none : models F=0) (i : Fin (4^n)) :
    peak F i=false := by
  have cap : (peak F i).toNat ≤ ∑ j, (peak F j).toNat := Finset.single_le_sum
    (f:=fun j : Fin (4^n) => (peak F j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [peak_count,none] at cap
  cases h : peak F i <;> simp_all

theorem no_hit (F : Formula n) (none : models F=0) (t i : ℕ) (inside : i < 4^n) :
    unseen F t i=1 := by
  have pos : 0<(4:ℕ)^n := by positivity
  induction t generalizing i with
  | zero => simp [unseen,show Sturm.reading F i=false from no_peak F none ⟨i,inside⟩]
  | succ t ih =>
    have l : leftSite (4^n) i < 4^n := by unfold leftSite; split <;> omega
    have r : rightSite (4^n) i < 4^n := by unfold rightSite; split <;> omega
    norm_num [unseen,show Sturm.reading F i=false from no_peak F none ⟨i,inside⟩,ih _ l,ih _ r]

def discovered (F : Formula n) : ℚ := 1-unseen F (horizon n) (4^n/2)

theorem calibrated (F : Formula n) :
    if 0<models F then 3/4 ≤ discovered F else discovered F=0 := by
  have positive : (0:ℕ)<4^n := by positivity
  have half : 4^n/2<4^n := Nat.div_lt_self positive (by decide)
  split
  · rename_i yes
    have upper := any_first_hit F yes ⟨_,half⟩ (horizon n)
    change 4*(horizon n:ℚ)*unseen F (horizon n) (4^n/2) ≤ _ at upper
    have scale : ((4^n:ℕ):ℚ)^2=(horizon n:ℚ) := by unfold horizon; norm_cast
    rw [scale] at upper
    have clock : (0:ℚ)<horizon n := by unfold horizon; positivity
    have miss : 4*unseen F (horizon n) (4^n/2) ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right clock).mp
      nlinarith only [upper]
    unfold discovered
    linarith
  · rename_i no; simp [discovered,no_hit F (Nat.eq_zero_of_not_pos no) _ _ half]

theorem approximate (F : Formula n) (reading : ℚ) (accuracy : |reading-discovered F|≤1/4) :
    3/8 < reading ↔ 0<models F := by
  obtain ⟨a,b⟩ := abs_le.mp accuracy
  have gap := calibrated F
  split at gap
  · rename_i yes; exact iff_of_true (by linarith) yes
  · rename_i no; exact iff_of_false (by linarith) no

def walkLanguage : Language := fun w => decide (3/8 < discovered (load w).source)

theorem walk_eq : walkLanguage=HistoryCNF.binarySATLanguage := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [walkLanguage,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  let F := (load w).source
  exact (approximate F (discovered F) (by simp)).trans ((models_pos F).trans (RobustWitness.load_sat w))

theorem walk_inP_iff : InP walkLanguage ↔ PEqualsNP := by
  rw [walk_eq,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.FoldedSAT.Pulse.Waiting
