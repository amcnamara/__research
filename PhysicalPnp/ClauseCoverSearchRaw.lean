import PhysicalPnp.ClauseCoverSearch
import PhysicalPnp.ClauseRepairRaw

/-! The candidate search starts with the ordinary binary input. A successful
return includes the original numeric assignment and the checked cut. The
size of a cover is a completeness condition, never auxiliary input. -/

namespace PhysicalPnp.ClauseCoverSearch

open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

def load (k : ℕ) (p : Packed) : Option Result :=
  (run k p.formula).map fun v => ⟨p,v.get⟩

def search (k : ℕ) (w : Word) := (SpectralRawFormula.parse w).bind (load k)

theorem certificate (k : ℕ) (w : Word) (r : Result) (hit : search k w=some r) :
    (∃F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,parsed,loaded⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp loaded
  subst r
  exact ClauseRepairRaw.verified_result _ _ parsed (sound k p.formula v found)

theorem on_cover (k : ℕ) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (names : Finset (Fin p.names.length)) (bound : names.card≤k) (cover : Covers names p.formula) :
    (search k w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  constructor
  · intro hit
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨F,hF,model⟩ := (certificate k w r hr).1
    exact ⟨F,hF,r.raw,model⟩
  · intro sat
    obtain ⟨p',hp,x,ok⟩ := (SpectralRawFormula.parse_sat w).mp sat
    obtain rfl := Option.some.inj (hp.symm.trans parsed)
    simpa [search,parsed,load] using complete k _ names bound cover x ok

end PhysicalPnp.ClauseCoverSearch
