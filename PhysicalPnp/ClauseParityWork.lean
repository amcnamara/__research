import PhysicalPnp.ClauseParitySearch
import PhysicalPnp.ClauseWalshToffoliRows
import PhysicalPnp.ClauseWalshCost
import PhysicalPnp.ParityBasisColumnCost

/-! Ledger for the dense decoder on a public Walsh formula. Keep the count
of table entries and predecessor reads distinct from the extraction of the
matrix, integer operations, and native input-tape movement. -/

namespace PhysicalPnp.ClauseParityWork

open LocalReferenceSpin (Formula)
open ClauseParityEnergy (weights supports moving)
open ClauseWalsh (table)

def rows (F : Formula n) := supports (moving (table F))
def checks (F : Formula n) := (ParityBasis.compile (rows F)).checks

def bank (F : Formula n) :=
  let P := ParityBasis.compile (rows F)
  ParityMinimum.build P.checks (rows F).length P.columns (weights (moving (table F)))

theorem exact_work (F : Formula n) :
    (bank F).entries=((rows F).length+1)*2^(checks F) ∧
      (bank F).transitions=2*(rows F).length*2^(checks F) := ParityMinimum.counts ..

theorem terms_three (F : Formula n) (short : ∀ c∈F,c.length≤3) : (rows F).length≤8*F.length := by
  simp only [rows,supports,List.length_map]
  exact (List.length_filter_le ..).trans (ClauseWalsh.width_three F short).2.2.1

theorem logarithmic (F : Formula n) (short : ∀ c∈F,c.length≤3) (C : ℕ)
    (few : checks F≤C*(F.length+1).log2) :
    (bank F).entries≤(8*F.length+1)*(F.length+1)^C ∧
      (bank F).transitions≤16*F.length*(F.length+1)^C := by
  have size := terms_three F short
  have power : 2^(checks F)≤(F.length+1)^C := calc
    _ ≤ 2^(C*(F.length+1).log2) := Nat.pow_le_pow_right (by decide) few
    _ = (2^((F.length+1).log2))^C := by rw [Nat.mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero _)) _
  rw [(exact_work F).1,(exact_work F).2]
  refine ⟨Nat.mul_le_mul (by omega) power,Nat.mul_le_mul (by omega) power⟩

theorem toffoli_work (want : ClauseReversibleControl.Bits n) :
    (bank (ClauseReversibleControl.formula want)).entries=8*(n+7) ∧
      (bank (ClauseReversibleControl.formula want)).transitions=16*(n+6) := by
  obtain ⟨cells,reads⟩ := exact_work (ClauseReversibleControl.formula want)
  have size : (rows (ClauseReversibleControl.formula want)).length=n+6 :=
    ClauseWalshToffoli.rows_length want
  have k : checks (ClauseReversibleControl.formula want)=3 := (ClauseWalshToffoli.compiled_rank want).2
  simp only [k,size] at cells reads
  omega

theorem toffoli_solution (want : ClauseReversibleControl.Bits n) :
    ClauseParitySearch.minimizer (ClauseReversibleControl.formula want)=ClauseReversibleControl.toffoli want :=
  (ClauseReversibleControl.model_iff ..).mp ((ClauseParitySearch.decision_correct _).2
    ⟨_,(ClauseReversibleControl.model_iff ..).2 rfl⟩)

theorem hundred_switches (want : ClauseReversibleControl.Bits 97) :
    let F := ClauseReversibleControl.formula want
    (bank F).entries=832 ∧ (bank F).transitions=1648 ∧
      (∀ d,(∃ x,ClauseSpectralSearch.witness F d=some x) ↔ 50≤d) :=
  ⟨(toffoli_work want).1,(toffoli_work want).2,ClauseReversibleControl.search_budget want⟩

end PhysicalPnp.ClauseParityWork
