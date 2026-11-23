import PhysicalPnp.ClauseWalshCliqueMatched
import PhysicalPnp.ClauseWalshCliqueTrellis
import PhysicalPnp.EqualityChainNative

/-! Two genuinely opposite binary SAT words with the same parity supports.
The public flag is the eighth input bit. The parity consistency search still
performs exponentially many branch attempts in every term order. -/

namespace PhysicalPnp.ClauseWalshClique

open private emitFormula emitLiteral frame from PhysicalPnp.HistoryCNF

def binary (n : ℕ) (b : Bool) := HistoryCNF.serialize (matched (0 : Fin (n+1)) b)

theorem spelling (n : ℕ) (b : Bool) :
    binary n b=EqualityChainNative.header++b::false::false::HistoryCNF.serialize (formula (n+1)) := by
  simp [binary,HistoryCNF.serialize,matched,Std.Sat.CNF.relabel,Std.Sat.CNF.Clause.relabel,
    emitFormula,emitLiteral,frame,EqualityChainNative.header]

theorem flag (n : ℕ) (b : Bool) : EqualityChainNative.eighth (binary n b)=b := by rw [spelling]; rfl

theorem binary_answer (n : ℕ) (b : Bool) : HistoryCNF.binarySATLanguage (binary n b)=b := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,binary,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨x,h⟩=>(matched_eval ..).1 h |>.1,fun h=>⟨fun _=>true,(matched_decides ..).trans h⟩⟩

theorem eight (n : ℕ) (b : Bool) : let M := EqualityChainNative.machine
    (M.run (M.initial (binary n b) []) 8).control=.halt (HistoryCNF.binarySATLanguage (binary n b)) := by
  dsimp only
  rw [binary_answer,EqualityChainNative.eight,flag]

theorem necessary (M : Machine) (n t₀ t₁ : ℕ)
    (no : (M.run (M.initial (binary n false) []) t₀).control=.halt false)
    (yes : (M.run (M.initial (binary n true) []) t₁).control=.halt true) : 8≤t₀ ∧ 8≤t₁ := by
  let tail := false::false::HistoryCNF.serialize (formula (n+1))
  rw [spelling] at no yes
  have same (t : ℕ) (early : t<8) := LastSymbolControl.prefix_control M EqualityChainNative.header
    (false::tail) (true::tail) t (show t≤EqualityChainNative.header.length by change t≤7; omega)
  constructor
  · by_contra! h
    exact Bool.noConfusion (M.halt_unique _ ((same t₀ h).symm.trans no) yes)
  · by_contra! h
    exact Bool.noConfusion (M.halt_unique _ no ((same t₁ h).trans yes))

theorem matched_attempts (hn : 2≤n) (i : Fin n) (b : Bool) (order : List (Finset (Fin n)))
    (same : order.Perm (matchedRows i b)) (want : Fin order.length→Bool) (w : Fin order.length→ℕ) :
    let P := ParityBasis.compile order
    2^n≤(ParityTrellisSearch.report P.columns w (P.syndrome want) order.length).attempts :=
  all_attempts hn order (same.trans (matched_rows_perm hn i b)) want w

theorem hundred_contrast (b : Bool) :
    let F := matched (0 : Fin 100) b
    let order := matchedRows (0 : Fin 100) b
    let ts := ClauseParityEnergy.moving (ClauseWalsh.table F)
    let P := ParityBasis.compile order
    (EqualityChainNative.machine.run (EqualityChainNative.machine.initial (binary 99 b) []) 8).control=
        .halt (HistoryCNF.binarySATLanguage (binary 99 b)) ∧
      2^100≤(ParityTrellisSearch.report P.columns (ClauseParityEnergy.weights ts)
        (P.syndrome (ClauseParityEnergy.desired ts)) order.length).attempts :=
  ⟨eight 99 b,matched_attempts (by decide) _ _ _ (List.Perm.refl _) _ _⟩

end PhysicalPnp.ClauseWalshClique
