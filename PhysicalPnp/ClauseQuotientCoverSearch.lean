import PhysicalPnp.ClausePairEqualities
import PhysicalPnp.ClauseCoverSearchRaw
import PhysicalPnp.ClauseEqualityQuotientWork

/-! Materialize the equalities justified by conditioned binary feasibility,
merge names, search for a small binary backdoor in the merged formula, and
lift the witness to the original physical sites and input names. -/

namespace PhysicalPnp.ClauseQuotientCoverSearch

open LocalReferenceSpin (Formula)
open ClauseEqualityQuotient (compile quotient lift restoreReport)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

def contract (F : Formula n) := quotient (ties F) F

theorem equivalent (F : Formula n) : (∃x,(contract F).eval x=true) ↔ ∃x,F.eval x=true :=
  ClauseEqualityQuotient.sat_of_entailed _ _ (entailed F)

def run (k : ℕ) (F : Formula n) : Option (Vector Bool n) :=
  let es := ties F
  let labels := compile es
  (ClauseCoverSearch.run k (F.relabel (ClauseEqualityQuotient.read labels))).map
    (fun v=>(restoreReport labels v).value)

theorem returns (k : ℕ) (F : Formula n) : (run k F).isSome=(ClauseCoverSearch.run k (contract F)).isSome := by
  simp [run,contract,quotient,ClauseEqualityQuotient.rep]

theorem sound (k : ℕ) (F : Formula n) (v : Vector Bool n) (hit : run k F=some v) : F.eval v.get=true := by
  obtain ⟨u,found,eq⟩ := Option.map_eq_some_iff.mp hit
  subst v
  have ok := ClauseEqualityQuotient.lift_model (ties F) F u.get (ClauseCoverSearch.sound _ _ u found)
  have read : (restoreReport (compile (ties F)) u).value.get=lift (ties F) u.get :=
    funext (ClauseEqualityQuotient.restore_read _ u)
  simpa only [read] using ok

theorem on_cover (k : ℕ) (F : Formula n) (names : Finset (Fin n)) (bound : names.card≤k)
    (cover : ClauseCoverSearch.Covers names (contract F)) : (run k F).isSome=true ↔ ∃ x,F.eval x=true := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,sound k F v hv⟩
  · intro sat
    obtain ⟨x,ok⟩ := (equivalent F).mpr sat
    rw [returns]
    exact ClauseCoverSearch.complete k _ names bound cover x ok

def search (k : ℕ) (w : Word) : Option Result :=
  (SpectralRawFormula.parse w).bind fun p => (run k p.formula).map (fun v=>⟨p,v.get⟩)

theorem certificate (k : ℕ) (w : Word) (r : Result) (hit : search k w=some r) :
    (∃F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,parsed,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp rest
  subst r
  exact ClauseRepairRaw.verified_result _ _ parsed (sound k _ v found)

theorem raw_on_cover (k : ℕ) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (names : Finset (Fin p.names.length)) (bound : names.card≤k)
    (cover : ClauseCoverSearch.Covers names (contract p.formula)) :
    (search k w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [search,parsed,SpectralRawFormula.parse_sat,parsed]
  simpa using on_cover k p.formula names bound cover

end PhysicalPnp.ClauseQuotientCoverSearch
