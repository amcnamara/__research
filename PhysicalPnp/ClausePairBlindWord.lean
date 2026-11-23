import PhysicalPnp.ClauseAffineBlindWord
import PhysicalPnp.ClausePairBlindCover
import PhysicalPnp.ClausePairBlindPinVerdict

/-! Every raw binary input admits an equivalent proper ternary spelling
where every pair projection inside one clause is full. Even the
projection-based reader that recovered equality cycles produces no candidate.
The size estimate counts the actual serialized names. -/

namespace PhysicalPnp.ClausePairBlindWord

open Std.Sat (CNF)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)
open ClauseAffineBlindSource (diagram triples tripleCount variableCount)
open ClausePairBlindPin (Shape)
open ClausePairBlindCover (cover)

def sparse (w : Word) := cover (diagram w)
def file (w : Word) := HistoryCNF.serialize (sparse w)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,sparse,ClausePairBlindCover.cover_sat,
    ←HistoryCNF.serialize_sat_iff]
  exact ClauseAffineBlindSource.equivalent w

private theorem diagram_shape (w : Word) :
    ((diagram w).map ClauseLocalBlocks.scope).Nodup ∧
    ∀c∈diagram w,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3) :=
  ClauseOccurrenceCycle.encode_proper (triples w) (ClauseOccurrencePadding.three _)

theorem shape (w : Word) : Shape (sparse w) := ClausePairBlindCover.proper_scopes _ (diagram_shape w)

theorem bad_zero (w : Word) : (sparse w).eval (fun _=>false)=false :=
  (ClausePairBlindCover.cover_zero _).trans (ClauseAffineBlindSource.bad_zero w)

def load (p : Packed) : Option Result :=
  (ClauseImplicationTernaryCover.repair p.formula).map fun v=>⟨p,v.get⟩

/-- Original numeric names accompany every returned assignment. -/
def search (w : Word) := (SpectralRawFormula.parse w).bind load

theorem certificate (w : Word) (r : Result) (hit : search w=some r) :
    (∃F : CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,parsed,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ClauseRepairRaw.verified_result _ _ parsed (ClauseImplicationTernaryCover.repair_sound _ _ ok)

/-- Includes scrambled clause and literal order, renamed sites, and
noncanonical encodings of numeric names. -/
theorem presented_failure (F : LocalReferenceSpin.Formula n) (G : LocalReferenceSpin.Formula m)
    (e : Fin n ≃ Fin m) (ordering : ClauseLocalBlocks.Presentation e F G) (names : Fin m ↪ ℕ)
    (raw : Word) (readable : HistoryCNF.parse raw=some (G.relabel names))
    (proper : Shape F) (zero : F.eval (fun _=>false)=false) : search raw=none := by
  obtain ⟨p,parsed,_⟩ := ClausePairBlindPin.raw_presented e F G ordering names raw readable
  have numeric : Shape (G.relabel names) := (ClausePairBlindPin.shape_relabel names G).mpr
    ((ClausePairBlindPin.shape_presented e F G ordering).mpr proper)
  have off : (G.relabel names).eval (fun _=>false)=false := (CNF.eval_relabel ..).trans
    ((ClausePairBlindPin.presented_eval e F G ordering (fun _=>false)).trans zero)
  simp [search,parsed,load,ClausePairBlindPin.raw_verdict _ _ _ readable parsed numeric,off]

theorem rejects (w : Word) : search (file w)=none := by
  let F := sparse w
  let p := SpectralRawFormula.pack (F.relabel Fin.val)
  have spelled : HistoryCNF.parse (file w)=some (F.relabel Fin.val) := HistoryCNF.parse_serialize _
  have parsed : SpectralRawFormula.parse (file w)=some p := by simp [p,SpectralRawFormula.parse,spelled]
  have proper := (ClausePairBlindPin.shape_relabel Fin.valEmbedding F).mpr (shape w)
  have off : (F.relabel Fin.val).eval (fun _=>false)=false := (CNF.eval_relabel ..).trans (bad_zero w)
  simp [search,parsed,load,ClausePairBlindPin.raw_verdict _ _ _ spelled parsed proper,off]

theorem sizes (w : Word) :
    (sparse w).length=10*tripleCount w.length+6 ∧
    ((sparse w).map List.length).sum=3*(10*tripleCount w.length+6) := by
  have hs := (ClauseAffineBlindSource.sizes w).2.1
  exact ⟨(ClausePairBlindCover.clause_count _).trans (congrArg (·+6) hs),
    (ClausePairBlindCover.literal_count _ (diagram_shape w)).trans (congrArg (fun m=>3*(m+6)) hs)⟩

theorem bit_length (w : Word) :
    (file w).length≤1+(2*(variableCount w.length+6)+3)*(4*(10*tripleCount w.length+6)) := by
  have records {n : ℕ} (F : LocalReferenceSpin.Formula n) :
      LocalCNF.records F=F.length+(F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons c t ih => simp only [LocalCNF.records,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢; omega
  have bound := HistoryCNF.serialize_length (sparse w)
  obtain ⟨cs,ls⟩ := sizes w
  rw [records,cs,ls] at bound
  have addr : (ClauseOccurrenceCycle.sites (ClauseParityFixedInput.spinCount w.length+1)
      (triples w).length+6).size≤variableCount w.length+6 := by
    rw [(ClauseAffineBlindSource.sizes w).1]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  apply bound.trans
  gcongr
  omega

def verifierFile (V : Machine) (w t : Polynomial ℕ) (x : Word) :=
  file (HistoryCNF.serialize (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)))

def language (V : Machine) (w t : Polynomial ℕ) : Language :=
  fun x=>HistoryCNF.binarySATLanguage (verifierFile V w t x)

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t=ClauseParityVerifier.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,verifierFile,HistoryCNF.binarySATLanguage_correct,equivalent,
    HistoryCNF.serialize_sat_iff,ClauseParityVerifier.language,ClauseParityVerifier.ternary_correct]

theorem p_equals_np_iff : PEqualsNP ↔ ∀(V : Machine) (w t : Polynomial ℕ),
    (∀x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,ClauseParityVerifier.p_equals_np_iff]

end PhysicalPnp.ClausePairBlindWord
