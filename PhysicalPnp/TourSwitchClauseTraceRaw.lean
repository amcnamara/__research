import PhysicalPnp.TourSwitchClauseTraceBank
import PhysicalPnp.ClauseOccurrenceQuotientPacking

/-! Renumbering all occurring variables transports each clock power trace.
The matched raw SAT and UNSAT files are accepted by the usual parser and
compiled with its actual dense numbering. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat PermutationPrimitiveWave

theorem returns_formula (F : CNF (Fin n)) (a : Fin n→Bool) (k : ℕ) :
    let missing:=slots F*EqualityChainCut.violations F a
    (returnSites (program (slots F) F a) k).card=if (D F-missing)∣k then D F else missing := by
  dsimp only
  have core := main_size F a
  have eq : (mainSites (countRow (slots F) F a)).card=D F-slots F*EqualityChainCut.violations F a := by omega
  rw [program_eq,returns_router _ (prime_generates _ (slot_prime F)),eq]
  simp [Dead,failed_blocks F a _ (slot_large F) (slot_prime F).two_le,D]

private theorem slots_relabel (F : CNF (Fin n)) (e : Fin n→Fin m) : slots (F.relabel e)=slots F := by
  simp [slots,width,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

theorem D_relabel (F : CNF (Fin n)) (e : Fin n→Fin m) : D (F.relabel e)=D F := by
  have shape : (F.relabel e).length=F.length := List.length_map _
  rw [D,D,slots_relabel,shape]

private theorem violations_relabel (F : CNF (Fin n)) (e : Fin n→Fin m) (c : Fin m→Bool) :
    EqualityChainCut.violations (F.relabel e) c=EqualityChainCut.violations F (c ∘ e) := by
  induction F with
  | nil => rfl
  | cons u F ih =>
    cases bit : u.eval (c ∘ e) <;> simp [EqualityChainCut.violations,CNF.relabel,bit] at ih ⊢ <;> exact ih

theorem trace_relabel (F : CNF (Fin n)) (e : Fin n≃Fin m) (k : ℕ) :
    powerTrace (F.relabel e) k=powerTrace F k := by
  rw [powerTrace,powerTrace,matrix_trace_returns,matrix_trace_returns,device,device,controlled_returns,controlled_returns]
  congr 1
  let shift : (Fin m→Bool)≃(Fin n→Bool):=e.symm.arrowCongr (Equiv.refl _)
  have term (c : Fin m→Bool) :
      (returnSites (program (slots (F.relabel e)) (F.relabel e) c) k).card =
        (returnSites (program (slots F) F (shift c)) k).card := by
    change _=(returnSites (program (slots F) F (c ∘ e)) k).card
    rw [returns_formula,returns_formula,slots_relabel,violations_relabel,D_relabel]
  simp_rw [term]
  exact shift.sum_comp (fun a=>(returnSites (program (slots F) F a) k).card)

noncomputable def rawPowerTrace (w : Word) (k : ℕ) : ℂ :=
  match SpectralRawFormula.parse w with
  | none => 0
  | some p => powerTrace p.formula k

/-- All raw spellings of a fully supported formula, with arbitrary injective
numeric addresses, have the same answer for every trace order. -/
theorem spelled_trace (w : Word) (F : CNF (Fin n)) (full : ClauseOccurrenceQuotient.Full F)
    (name : Fin n ↪ ℕ) (parsed : HistoryCNF.parse w=some (F.relabel name)) (k : ℕ) :
    rawPowerTrace w k=powerTrace F k := by
  obtain ⟨e,restore,_⟩:=ClauseOccurrenceQuotient.packing_names F full name
  simp only [rawPowerTrace,SpectralRawFormula.parse,parsed,Option.map_some]
  change powerTrace (SpectralRawFormula.pack (F.relabel name)).formula k=_
  rw [←restore,trace_relabel]

def bankFile (n : ℕ) (b : Bool) := HistoryCNF.serialize (unitBank n b)

theorem bank_supported (n : ℕ) (b : Bool) : ClauseOccurrenceQuotient.Full (unitBank n b) := by
  intro i
  exact ⟨[(i,true)],List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩,by simp⟩

theorem bank_file_trace (n : ℕ) (b : Bool) (k : ℕ) :
    rawPowerTrace (bankFile n b) k=powerTrace (unitBank n b) k :=
  spelled_trace _ _ (bank_supported _ _) Fin.valEmbedding (HistoryCNF.parse_serialize _) k

theorem bank_file_answer (n : ℕ) (b : Bool) : HistoryCNF.binarySATLanguage (bankFile (n+1) b)=b := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,bankFile,HistoryCNF.serialize_sat_iff,bank_sat]

theorem raw_bank_short (n k : ℕ) (early : k<2*n+1+slots (unitBank n true)) :
    rawPowerTrace (bankFile n true) k=rawPowerTrace (bankFile n false) k := by
  rw [bank_file_trace,bank_file_trace,bank_short n k early]

end PhysicalPnp.TourSwitchClauseRouter
