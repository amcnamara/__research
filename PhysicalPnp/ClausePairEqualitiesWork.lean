import PhysicalPnp.ClauseQuotientCoverSearch
import PhysicalPnp.ClauseLinearTwoProbeWork
import PhysicalPnp.ClauseCoverSearchBudget

/-! Materialize all ordered candidate pairs and run the two constrained
binary searches on each pair. Costs include the eager list of pairs and
the emitted equality edges. -/
namespace PhysicalPnp.ClauseQuotientCoverSearch

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseLinearTwoProbe (probeReport probeBudget)

def selectReport (test : α→Meter Bool) : List α→Meter (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let result := test x
    let rest := selectReport test xs
    ⟨if result.value then x::rest.value else rest.value,result.work+rest.work+2⟩

theorem select_value (test : α→Meter Bool) (xs : List α) :
    (selectReport test xs).value=xs.filter (fun x=>(test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).value <;> simp [selectReport,h,ih]

theorem select_work (test : α→Meter Bool) (xs : List α) (B : ℕ) (cost : ∀x,(test x).work≤B) :
    (selectReport test xs).work≤1+xs.length*(B+2) := by
  induction xs with
  | nil => simp [selectReport]
  | cons x xs ih =>
    have head := cost x
    simp only [selectReport,List.length_cons,Nat.succ_mul]
    omega

def query (F : Formula n) (p : Fin n×Fin n) : Meter Bool :=
  let left := probeReport F p.1 false p.2 true
  let right := probeReport F p.1 true p.2 false
  ⟨left.value && right.value,left.work+right.work+1⟩

def tiesReport (F : Formula n) : Meter (List (Fin n×Fin n)) :=
  let out := selectReport (query F) (pairs n)
  ⟨out.value,out.work+8*n*n+4*n+2⟩

theorem ties_value (F : Formula n) : (tiesReport F).value=ties F := by
  simp [tiesReport,select_value,ties,query,paired,ClauseLinearTwoProbe.probe_value]

theorem ties_work (F : Formula n) (L : ℕ) (names : n≤L) (size : LocalCNF.records F≤L) :
    (tiesReport F).work≤1024*(L+1)^5 := by
  have clauses := (LocalCNF.counts_le_records F).1.trans size
  have coarse : probeBudget n F.length (LocalCNF.records F)≤probeBudget L L L := by
    unfold probeBudget
    gcongr
  have each (p : Fin n×Fin n) : (query F p).work≤2*probeBudget L L L+1 := by
    have left := (ClauseLinearTwoProbe.probe_work F p.1 false p.2 true).trans coarse
    have right := (ClauseLinearTwoProbe.probe_work F p.1 true p.2 false).trans coarse
    change _+_+1≤_
    omega
  have trace := select_work (query F) (pairs n) _ each
  rw [pair_count] at trace
  calc
    _≤1+n*n*(2*probeBudget L L L+1+2)+8*n*n+4*n+2 := by
      simp only [tiesReport]; omega
    _≤1+L*L*(2*probeBudget L L L+1+2)+8*L*L+4*L+2 := by gcongr
    _≤1024*(L+1)^5 := by unfold probeBudget; ring_nf; omega

end PhysicalPnp.ClauseQuotientCoverSearch
