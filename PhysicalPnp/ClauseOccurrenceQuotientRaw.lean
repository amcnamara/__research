import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ClauseTriangleRepair
import PhysicalPnp.ClauseOverlapLadderRaw

/-! Run the actual raw quotient repair, then pull its numeric-name witness back
to the source CNF and every private occurrence. The input word may use
arbitrary sparse names and any valid spelling of the numeric addresses. -/
namespace PhysicalPnp.ClauseOccurrenceQuotient

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle
open ClauseLocalBlocks (Presentation ByScopeAffine)
open SpectralRawFormula (pack)
open private outer_eval inner from PhysicalPnp.ClauseLocalBlocksPresentation

private theorem displayed_eval (e : Fin n ≃ Fin k) (F : Formula n) (G : Formula k)
    (p : Presentation e F G) (x : Bits k) : G.eval x=F.eval (x∘e) := by
  obtain ⟨H,outer,rows⟩ := p
  exact ((inner rows).2.1 x).symm.trans ((outer_eval outer x).symm.trans (CNF.eval_relabel e x F))

private theorem raw_original (A : Source n m) (e : Fin (sites n m) ≃ Fin k) (G : Formula k)
    (p : Presentation e (formula A) G) (f : Fin k ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    HistoryCNF.BinarySAT w ↔ ∃x,(original A).eval x=true := by
  classical
  rw [←ClauseOccurrenceCycle.sat_iff A]
  simp only [HistoryCNF.BinarySAT,parsed,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨x,hit⟩
    exact ⟨(x∘f)∘e,(displayed_eval e _ G p (x∘f)).symm.trans ((CNF.eval_relabel f x G).symm.trans hit)⟩
  · rintro ⟨x,pass⟩
    let y := x∘e.symm
    let read := Function.extend f y (fun _=>false)
    have back : read∘f=y := Function.extend_comp f.injective _ _
    have undo : y∘e=x := by funext j; simp [y]
    exact ⟨read,(CNF.eval_relabel f read G).trans (back ▸ (displayed_eval e _ G p y).trans (undo ▸ pass))⟩

theorem raw_selector (A : Source n m) (full : Full (original A)) (aff : ByScopeAffine (original A))
    (e : Fin (sites n m) ≃ Fin k) (G : Formula k) (p : Presentation e (formula A) G)
    (f : Fin k ↪ ℕ) (w : Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseTriangleRepair.search w).isSome=true ↔ ∃x,(original A).eval x=true := by
  obtain ⟨d,display⟩ := packed_as_presentation e (formula A) G p (full_occurrence A full) f
  have decoded : SpectralRawFormula.parse w=some (pack (G.relabel f)) := by simp [SpectralRawFormula.parse,parsed]
  obtain ⟨small,closed⟩ := presented_by_scope A d _ display aff
  exact (ClauseTriangleRepair.on_affine w _ decoded small closed).trans (raw_original A e G p f w parsed)

/-- The certificate returned by the public code produces an actual source model.
Every private occurrence and relay in that same certificate carries its source bit. -/
theorem returned_model (A : Source n m) (e : Fin (sites n m) ≃ Fin k) (G : Formula k)
    (p : Presentation e (formula A) G) (f : Fin k ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some (G.relabel f))
    (r : SpectralRawSearch.Result) (hit : ClauseTriangleRepair.search w=some r) :
    let y := (r.raw∘f)∘e
    (original A).eval (project n m y)=true ∧ y=lift A (project n m y) := by
  obtain ⟨H,actual,pass⟩ := (ClauseTriangleRepair.certificate w r hit).1
  have id := Option.some.inj (actual.symm.trans parsed)
  subst H
  have good := (displayed_eval e _ G p (r.raw∘f)).symm.trans ((CNF.eval_relabel f r.raw G).symm.trans pass)
  exact ⟨project_accepts A _ good,extend_unique A _ good⟩

theorem encode_selector (F : Formula n) (slots : ThreeSlots F) (full : Full F) (aff : ByScopeAffine F)
    (e : Fin (sites n F.length) ≃ Fin k) (G : Formula k) (p : Presentation e (encode F slots) G)
    (f : Fin k ↪ ℕ) (w : Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseTriangleRepair.search w).isSome=true ↔ ∃x,F.eval x=true := by
  simpa only [original_source] using raw_selector (source F slots) (by simpa using full)
    (by simpa using aff) e G p f w parsed

theorem ladder_three (a d : ClauseOverlapLadder.Word b) : ThreeSlots (ClauseOverlapLadder.formula a d) :=
  fun _ h=>(ClauseOverlapLadder.clause_shape a d h).1

/-- Independent presentations are allowed before and after occurrence splitting. -/
theorem ladder_selector (hb : 0<b) (a d : ClauseOverlapLadder.Word b)
    (l : Fin (ClauseOverlapLadder.count b) ≃ Fin n) (F : Formula n)
    (originalDisplay : Presentation l (ClauseOverlapLadder.formula a d) F) (slots : ThreeSlots F)
    (e : Fin (sites n F.length) ≃ Fin k) (G : Formula k) (expandedDisplay : Presentation e (encode F slots) G)
    (f : Fin k ↪ ℕ) (w : Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseTriangleRepair.search w).isSome=true ↔ ClauseOverlapLadder.total a=ClauseOverlapLadder.total d := by
  have full := full_presented l _ F originalDisplay (full_ladder a d)
  have aff := (ClauseLocalBlocks.presented l _ F originalDisplay (ClauseOverlapLadder.narrow a d)
    (ClauseOverlapLadder.by_scope_affine a d)).2.1
  exact (encode_selector F slots full aff e G expandedDisplay f w parsed).trans
    (ClauseOverlapLadder.presented_models hb a d l F originalDisplay)

private theorem unchanged (F : Formula n) : Presentation (Equiv.refl _) F F := by
  have all (cs : Formula n) : List.Forall₂ List.Perm cs cs := by
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (.refl c) ih
  exact ⟨F,by change (F.relabel id).Perm F; simp,all F⟩

theorem canonical_ladder (hb : 0<b) (a d : ClauseOverlapLadder.Word b) :
    (ClauseTriangleRepair.search (HistoryCNF.serialize (encode (ClauseOverlapLadder.formula a d)
      (ladder_three a d)))).isSome=true ↔ ClauseOverlapLadder.total a=ClauseOverlapLadder.total d :=
  ladder_selector hb a d (Equiv.refl _) _ (unchanged _) (ladder_three a d) (Equiv.refl _) _
    (unchanged _) Fin.valEmbedding _ (HistoryCNF.parse_serialize _)

end PhysicalPnp.ClauseOccurrenceQuotient
