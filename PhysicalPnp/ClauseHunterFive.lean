import PhysicalPnp.ClauseHunterFiveTable

/-! Prim's executable maximum-overlap tree yields a positive lower bound
and a returned public model for the five-variable formula. -/
namespace PhysicalPnp.ClauseHunter

open FiveTable
open ClauseFrontierAffine (constraints residual)
open ClauseFrontierFlatCount (affineCount affineCount_eq failureCount space)
open ClauseFrontierForest (lower)
open ClauseLocalAffine (Bits)

private theorem links_from_weights (q : ClauseFrontierForest.Query V) (rows : List V)
    (w : Fin rows.length → Fin rows.length → ℕ)
    (entries : ∀i j,q [rows.get i,rows.get j]=w i j) :
    (planRows q rows).links=(tree w (List.finRange rows.length)).map (relink rows.get) := by
  have h : (fun i j=>((pairTable q rows).get i).get j)=w :=
    funext fun i=>funext fun j=>(pair_get q rows i j).trans (entries i j)
  exact congrArg (fun weights=>(tree weights (List.finRange rows.length)).map (relink rows.get)) h

private theorem wide_estimate (F : Std.Sat.CNF (Fin n))
    (empty : constraints F=[]) (allRows : residual F=F)
    (w : Fin F.length → Fin F.length → ℕ) (entries : ∀i j, failureCount ([] : List (ClauseLocalAffine.Equation n))
      [F.get i,F.get j]=w i j) :
    estimate F = affineCount ([] : List (ClauseLocalAffine.Equation n)) -
      ClauseFrontierForest.volume (failureCount []) ((tree w (List.finRange F.length)).map (relink F.get)) := by
  unfold estimate plan lower
  rw [empty,allRows,links_from_weights _ F w entries]

private theorem tree_volume : indexedVolume (tree overlap (List.finRange five.length))=31 := by
  set_option maxRecDepth 12000 in set_option maxHeartbeats 2000000 in decide +kernel

/-- The actual Gaussian queries on the public pair table produce this Prim
bound. The signed score is 32 ambient settings minus 34 single failures plus
three positive edges of the four-cycle. -/
theorem five_estimate : estimate five=1 := by
  have size : affineCount ([] : List (ClauseLocalAffine.Equation 5))=32 := by
    simp [affineCount_eq,space,Bits]
  have count := (indexed_volume (tree overlap (List.finRange five.length))).trans tree_volume
  have wide := wide_estimate five parts.1 parts.2 overlap overlap_at
  conv at wide => rhs; lhs; exact size
  conv at wide => rhs; rhs; exact count
  exact wide

/-- The verified pinning routine on the typed input returns one of exactly
two possible public models. -/
theorem five_candidate : ∃v, candidate five=some v ∧
    (v.get=(fun i=>(13:ℕ).testBit i.val) ∨ v.get=(fun i=>(21:ℕ).testBit i.val)) := by
  obtain ⟨v,found,model⟩ := candidate_positive five (by rw [five_estimate]; decide)
  exact ⟨v,found,(five_semantics _).mp model⟩

end PhysicalPnp.ClauseHunter
