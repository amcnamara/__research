import PhysicalPnp.FixedSearchDisagreement

/-! Recover the base formula from a real false-pin question. Its leading
coordinate is also the number of earlier pin clauses. A guest can try to
predict any fixed assignment of that original dense formula. -/
namespace PhysicalPnp.FixedSearch.WitnessView

open Std.Sat
open Disagreement (questions)
open private eval_grows from PhysicalPnp.BackgroundAdvice

/-- Recover the queried coordinate and the original dense clause list.
This parser is executable on arbitrary ordinary binary query words. -/
def view (x : Word) : Option (ℕ × CNF ℕ) :=
  match HistoryCNF.parse x with
  | some ([(i,false)]::rest) => some (i,rest.drop i)
  | _ => none

theorem unpin (F earlier : CNF (Fin d)) (i : Fin d) (count : earlier.length=i.val) :
    view (HistoryCNF.serialize (pin (earlier++F) i false))=some (i.val,F.relabel Fin.val) := by
  simp only [view,HistoryCNF.parse_serialize,pin,CNF.relabel,CNF.Clause.relabel,List.map_cons,
    List.map_nil,List.map_append]
  rw [←count]
  simp

/-- An arbitrary assignment rule on numerical names. The one-bit reply
is false exactly when the search should keep the proposed true bit. -/
def predict (provide : CNF ℕ → ℕ → Bool) (x : Word) : Bool :=
  match view x with
  | some (i,F) => !(provide F i)
  | none => false

def candidate (provide : CNF ℕ → ℕ → Bool) (F : CNF (Fin d)) (i : Fin d) := provide (F.relabel Fin.val) i.val

private theorem follow (provide : CNF ℕ → ℕ → Bool) (F earlier : CNF (Fin d)) (is : List (Fin d))
    (order : ∀ (k : ℕ) (hk : k < is.length), is[k].val=earlier.length+k) :
    ∀z∈questions (candidate provide F) (earlier++F) is, predict provide z.1=z.2 := by
  induction is generalizing earlier with
  | nil => simp [questions]
  | cons i rest ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · have first := order 0 (by simp)
      have count : earlier.length=i.val := by simpa using first.symm
      simp only [predict,unpin F earlier i count,candidate]
    · apply ih ([(i,candidate provide F i)]::earlier) _ z tail
      intro k hk
      have coord := order (k+1) (by simp; omega)
      simp only [List.getElem_cons_succ,List.length_cons] at coord ⊢
      omega

/-- Each actual test for the chosen witness can be answered from the
file alone, despite earlier pins and any leading units in the base. -/
theorem predicts (provide : CNF ℕ → ℕ → Bool) (F : CNF (Fin d)) :
    ∀z∈questions (candidate provide F) F (List.finRange d),predict provide z.1=z.2 := by
  simpa only [List.nil_append] using
    follow provide F [] (List.finRange d) (fun k hk=>by simp)

/-- One polynomial catches every raw file on which a polynomial-clock
bit predictor's assignment works. Correct SAT decisions on alternate
pin branches, or on other formulas, are unnecessary. -/
theorem physical_family (provide : CNF ℕ → ℕ → Bool) (efficient : InP (predict provide)) :
    ∃ p r : Polynomial ℕ, ∀ (x : Word) (f : SpectralRawFormula.Packed),
      SpectralRawFormula.parse x=some f → f.formula.eval (candidate provide f.formula)=true →
      ∀ (e s : ℕ), e+s≤239 → ∀b : PhysicalRace.Bench e s,
        (PhysicalRace.record b (p.eval x.length) x).1.isSome=true ∧
        (PhysicalRace.record b (p.eval x.length) x).2≤r.eval x.length := by
  obtain ⟨M,clock,solves⟩ := efficient
  let p := deadline M clock
  refine ⟨p,PhysicalRace.costPolynomial p,fun x f parsed valid e s ok b=>⟨?_,?_⟩⟩
  · let u := p.eval x.length
    have late : u=index M+clock.eval (querySize x.length) := deadline_eval M clock _
    have hit : (search u x).isSome=true := by
      apply (search_hits u x).mpr
      refine ⟨u,le_rfl,(stage_hits u x).mpr ⟨index M,by omega,(Disagreement.trial_iff _ parsed).mpr
        ⟨candidate provide f.formula,valid,?_⟩⟩⟩
      intro z hz
      have short := Disagreement.question_bound _ _ _ z hz
      have raw : z.1.length≤querySize x.length := short.trans (by simpa using input_bound x f parsed)
      have onTime : clock.eval z.1.length≤u :=
        (eval_grows clock raw).trans ((Nat.le_add_left _ (index M)).trans late.ge)
      rw [catalog_index,Program.answer,Program.native,M.halt_persists _ onTime (solves z.1)]
      have correct := predicts provide f.formula z hz
      cases bit : predict provide z.1 <;> simpa [bit,Program.label] using correct
    simpa only [PhysicalRace.record,PhysicalRace.measure_agrees PhysicalRace.portCost ok] using hit
  · rw [PhysicalRace.cost_eval]
    exact PhysicalRace.record_bound ..

end PhysicalPnp.FixedSearch.WitnessView
