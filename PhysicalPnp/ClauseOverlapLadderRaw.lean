import PhysicalPnp.ClauseOverlapLadderAffine
import PhysicalPnp.ClauseLocalBlocksNumeric
import PhysicalPnp.ClauseRepairRaw

/-! Both public raw selectors consume the ordinary binary words. Numeric names
may be arbitrarily sparse, and a parsed numeral may use redundant high zeros. -/
namespace PhysicalPnp.ClauseOverlapLadder

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (Presentation)

theorem presented_models (hb : 0<b) (a d : Word b) (e : Fin (count b) ≃ Fin m)
    (G : Formula m) (p : Presentation e (formula a d) G) :
    (∃x,G.eval x=true) ↔ total a=total d := by
  have same := (ClauseLocalBlocks.presented e _ G p (narrow a d) (by_scope_affine a d)).2.2
  constructor
  · rintro ⟨x,good⟩
    exact (joined_sat_iff hb a d).mp ⟨x∘e,(same x).symm.trans good⟩
  · intro agree
    let x := witness a d ∘ e.symm
    have undo : x∘e=witness a d := by funext i; simp [x]
    exact ⟨x,(same x).trans (undo ▸ witness_accepts hb a d agree)⟩

/-- The only assumption about the spelling is its ordinary parser result.
An embedding assigns a distinct arbitrary natural number to each logical name. -/
theorem raw_presented_sat (hb : 0<b) (a d : Word b) (e : Fin (count b) ≃ Fin m)
    (G : Formula m) (p : Presentation e (formula a d) G) (f : Fin m ↪ ℕ)
    (w : PhysicalPnp.Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    HistoryCNF.BinarySAT w ↔ total a=total d := by
  classical
  rw [←presented_models hb a d e G p]
  simp only [HistoryCNF.BinarySAT,parsed,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨x,pass⟩
    exact ⟨x∘f,(CNF.eval_relabel f x G).symm.trans pass⟩
  · rintro ⟨x,pass⟩
    let r := Function.extend f x (fun _=>false)
    have back : r∘f=x := by funext j; exact f.injective.extend_apply x (fun _ : ℕ => false) j
    exact ⟨r,(CNF.eval_relabel f r G).trans (back ▸ pass)⟩

/-- The actual program returns the parity decision even after reindexing variables,
permuting clauses and independently permuting every clause's literals. -/
theorem raw_selector (method : ClauseRepairRaw.Method) (hb : 0<b) (a d : Word b)
    (e : Fin (count b) ≃ Fin m) (G : Formula m) (p : Presentation e (formula a d) G)
    (f : Fin m ↪ ℕ) (w : PhysicalPnp.Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseRepairRaw.search method w).isSome=true ↔ total a=total d := by
  have packed : SpectralRawFormula.parse w=some (SpectralRawFormula.pack (G.relabel f)) := by
    simp [SpectralRawFormula.parse,parsed]
  obtain ⟨small,closed⟩ :=
    ClauseLocalBlocks.packed_presentation e _ G p f (narrow a d) (by_scope_affine a d)
  exact (ClauseRepairRaw.on_affine method w _ packed small closed).trans
    (raw_presented_sat hb a d e G p f w parsed)

theorem canonical_selector (method : ClauseRepairRaw.Method) (hb : 0<b) (a d : Word b) :
    (ClauseRepairRaw.search method (HistoryCNF.serialize (formula a d))).isSome=true ↔ total a=total d := by
  let F := formula a d
  have p : Presentation (Equiv.refl _) F F := by
    have pairs (cs : Formula (count b)) : List.Forall₂ List.Perm cs cs := by
      induction cs with
      | nil => exact .nil
      | cons c cs ih => exact .cons (.refl c) ih
    refine ⟨F,?_,pairs F⟩
    change (F.relabel id).Perm F
    simp
  exact raw_selector method hb a d (Equiv.refl _) F p Fin.valEmbedding _ (HistoryCNF.parse_serialize F)

/-- Decode a returned numeric-name assignment all the way to the original
separators and both private chains. -/
theorem returned_chains (method : ClauseRepairRaw.Method) (a d : Word b)
    (e : Fin (count b) ≃ Fin m) (G : Formula m) (p : Presentation e (formula a d) G)
    (f : Fin m ↪ ℕ) (w : PhysicalPnp.Word) (parsed : HistoryCNF.parse w=some (G.relabel f))
    (r : SpectralRawSearch.Result) (hit : ClauseRepairRaw.search method w=some r) :
    let x := (r.raw ∘ f) ∘ e
    Chain (common x) a (privateBits x false) ∧ Chain (common x) d (privateBits x true) := by
  obtain ⟨H,read,good⟩ := (ClauseRepairRaw.certificate method w r hit).1
  have eq := Option.some.inj (read.symm.trans parsed)
  subst H
  have same := (ClauseLocalBlocks.presented e _ G p (narrow a d) (by_scope_affine a d)).2.2 (r.raw∘f)
  exact (formula_eval ..).mp (same.symm.trans ((CNF.eval_relabel f r.raw G).symm.trans good))

end PhysicalPnp.ClauseOverlapLadder
