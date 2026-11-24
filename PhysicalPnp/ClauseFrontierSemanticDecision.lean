import PhysicalPnp.ClauseFrontierSemanticNative
import PhysicalPnp.ClauseFrontierOrder

/-! Test the actual finite suffix languages at the first packed variable. A
polynomial reader correct on all these promised public files exists exactly
when ordinary P equals NP. The promise includes an explicit common completion. -/
namespace PhysicalPnp.ClauseFrontierSemantic

open SpectralRawFormula (pack restrict)
open OptimalCertificates (complement)
open HistoryCNF (BinarySAT binarySATLanguage)
open ClauseFrontierOrder (residual decision mix)

private theorem decision_branch [DecidableEq α] (F : Std.Sat.CNF α) (i : α) (bit : Bool) (a : α→Bool) :
    decision F {i} (fun _=>bit) a=branch F i bit a := by
  unfold decision branch
  congr 1
  funext j
  by_cases h:j=i <;> simp [mix,Function.update_apply,h]

def future (R : BinarySATRaw.Formula) (bit : Bool) :=
  residual (pack (board R)).formula {first R} (fun _=>bit)

theorem mem_future (R : BinarySATRaw.Formula) (bit : Bool) (a : Fin (pack (board R)).names.length→Bool) :
    a∈future R bit ↔ branch (pack (board R)).formula (first R) bit a=true := by
  simp [future,ClauseFrontierOrder.residual,decision_branch]

theorem common_suffix (R : BinarySATRaw.Formula) (b : Bool) : (fun _=>true)∈future R b := by
  rw [mem_future]
  have taken := packed_branch (board R) (first R) b (fun _=>true)
  simpa [SpectralRawFormula.restrict,Function.comp_def,first_name] using taken.trans
    (by simpa only [first_name] using both_live R b)

theorem future_subset (R : BinarySATRaw.Formula) (l r : Bool) :
    future R l⊆future R r ↔ Included (board R) tag l r := by
  rw [←first_name R,←packed_included]
  exact ⟨fun h a y=>(mem_future ..).mp (h ((mem_future ..).mpr y)),
    fun h a y=>(mem_future ..).mpr (h a ((mem_future ..).mp y))⟩

theorem future_eq_iff (R : BinarySATRaw.Formula) :
    future R false=future R true ↔ ¬∃a,(BinarySATRaw.meaning R).eval a=true := by
  rw [Finset.Subset.antisymm_iff,future_subset,future_subset,inclusion_iff,and_iff_left (right_in_left R)]

/-- The union has a public representation on this family whichever answer the
equality test returns. -/
theorem future_union (R : BinarySATRaw.Formula) :
    future R false ∪ future R true = future R false :=
  Finset.union_eq_left.mpr ((future_subset R true false).mpr (right_in_left R))

/-- Arbitrary fixed native decisions may behave freely outside the promised image. -/
def Correct (Q : Language) : Prop := ∀R,Q (output R)=true ↔ future R false=future R true

theorem raw_reduction (Q : Language) (answers : Correct Q) :
    Q ∘ reduce = complement binarySATLanguage := by
  funext x
  obtain ⟨R,eq,sat⟩:=image x
  apply Bool.eq_iff_iff.mpr
  change Q (reduce x)=true ↔ (!(binarySATLanguage x))=true
  rw [eq,answers,future_eq_iff,←sat,←HistoryCNF.binarySATLanguage_correct]
  cases binarySATLanguage x <;> decide

private theorem pin_source (R : BinarySATRaw.Formula) :
    BinarySAT (TotalWitnessBit.pin false (output R)) ↔ ∃a,(BinarySATRaw.meaning R).eval a=true := by
  rw [TotalWitnessBit.pin_iff (parse_output R)]
  constructor
  · rintro ⟨a,model,off⟩
    have hit : branch (board R) tag (a tag) a=true := by
      simpa [branch,Function.update_eq_self] using model
    rw [branches,off] at hit
    have both : a tag=false ∧ (BinarySATRaw.meaning R).eval (TotalWitnessBit.Guard.old a)=true := by simpa using hit
    exact ⟨_,both.2⟩
  · intro sat
    obtain ⟨a,hit,off⟩:=(separating_iff R).mpr sat
    refine ⟨Function.update a tag false,hit,?_⟩
    rw [Function.update_of_ne (by decide : 0≠tag)]
    simpa [branches] using off

/-- Pinning the bypass false gives a single SAT call for testing a difference
on every file in the promised image. -/
def pinReader : Language := complement (binarySATLanguage ∘ TotalWitnessBit.pin false)

theorem pin_correct : Correct pinReader := by
  intro R
  rw [future_eq_iff,←pin_source,←HistoryCNF.binarySATLanguage_correct]
  change (!(binarySATLanguage _))=true ↔ ¬binarySATLanguage _=true
  cases binarySATLanguage (TotalWitnessBit.pin false (output R)) <;> decide

theorem p_iff : (∃ Q : Language,InP Q ∧ Correct Q) ↔ PEqualsNP := by
  constructor
  · rintro ⟨Q,poly,ok⟩
    have no := MachineReduction.pullback reduce Native.writes_reduce poly
    rw [raw_reduction Q ok] at no
    exact HistoryWriter.Reduction.raw_sat_iff.mp (by
      simpa only [OptimalCertificates.twice] using OptimalCertificates.p_complement no)
  · intro collapse
    exact ⟨pinReader,OptimalCertificates.p_complement
      (MachineReduction.pullback _ (TotalWitnessBit.writes_pin false)
        (HistoryWriter.Reduction.raw_sat_iff.mpr collapse)),pin_correct⟩

theorem p_inclusion_iff :
    (∃ Q : Language,InP Q ∧ ∀R,Q (output R)=true ↔ future R false⊆future R true) ↔ PEqualsNP := by
  simpa only [Correct,future_eq_iff,future_subset,inclusion_iff] using p_iff

end PhysicalPnp.ClauseFrontierSemantic
