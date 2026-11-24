import PhysicalPnp.IncidenceBagFormulaMountWork
import PhysicalPnp.IncidenceBagFormulaNames
import PhysicalPnp.IncidenceBagFormulaCompare
import PhysicalPnp.ClauseLocalBlocksParse

/-! Validate a supplied array of public names and a stored nice term on the
original word. Comparisons of numeric keys are priced in bits, including all
digits of the supplied names. Structural movement and row pointers use indexed
units. A rejected file or chart never triggers the Boolean table search. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Std.Sat
open Work (Term Job)

def price (L : ℕ) (names : Array ℕ) := L+nameBits names+2

private def checkNames (L : ℕ) (t : Term 0 0) (names : Array ℕ) (F : CNF ℕ) : Job Bool :=
  let bits:=price L names
  let ids:=uniqueNames bits names.toList
  let built:=emitReport (nameAt names) t emptyNames 0
  let same:=compareFormula bits F built.value.closed
  ⟨ids.value && same.value, 4*(names.size+bits+1)+ids.work+built.work+same.work+2⟩

private def matchTerm (L : ℕ) (t : Term 0 0) (names : Array ℕ) (F : CNF ℕ) : Job Bool :=
  let n:=sizeReport t
  if names.size=n.value then
    let result:=checkNames L t names F
    ⟨result.value,n.work+result.work+2⟩
  else ⟨false,n.work+2⟩

def validate (x : Word) (t : Term 0 0) (names : Array ℕ) : Job Bool :=
  let raw:=ClauseLocalBlocks.parseNames x
  let L:=x.length
  let cost:=raw.work*(L+1)+L+2
  match raw.value with
  | none=>⟨false,cost⟩
  | some F=>let matched:=matchTerm L t names F; ⟨matched.value,cost+matched.work⟩

theorem validate_iff (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (validate x t names).value=true ↔ names.size=slots t ∧
      ∃ F,HistoryCNF.parse x=some F ∧ accepts (proposal t names) F=true := by
  cases raw:HistoryCNF.parse x with
  | none=>simp [validate,ClauseLocalBlocks.parseNames_value,raw]
  | some F=>
    by_cases count:names.size=slots t
    · simp only [validate,ClauseLocalBlocks.parseNames_value,raw,matchTerm,size_value,count,if_true,
        checkNames,Bool.and_eq_true,unique_iff,emit_value,compare_iff,Option.some.injEq,exists_eq_left',true_and,
        accepts_iff,proposal_names t names count]
      exact and_congr_right fun _=>by rw [←generated_eq]; rfl
    · simp [validate,ClauseLocalBlocks.parseNames_value,raw,matchTerm,count]

private theorem clause_length_le (F : CNF ℕ) (c : CNF.Clause ℕ) (row:c∈F) : c.length≤occurrences F := by
  induction F with
  | nil=>simp at row
  | cons d ds ih=>
    rcases List.mem_cons.mp row with rfl|old
    · simp [occurrences]
    · exact (ih old).trans (by simp [occurrences])

private theorem fits_of_records (F : CNF ℕ) (S : ℕ) (b : F.length+occurrences F≤S) : Fits S F :=
  ⟨by omega,fun c h=>(clause_length_le F c h).trans (by omega)⟩

private theorem parsed_fit (x : Word) (F : CNF ℕ) (read : HistoryCNF.parse x=some F) : Fits x.length F := by
  apply fits_of_records
  have h:=(SpectralRawFormula.parse_budget x (SpectralRawFormula.pack F) (by simp [SpectralRawFormula.parse,read])).2
  rw [SpectralRawFormula.clause_shape] at h
  simp only [SpectralRawFormula.pack,List.length_map] at h
  unfold occurrences; omega

private theorem emitted_fit (t : Term 0 0) (names : Array ℕ) : Fits (footprint t) (generated t names) := by
  apply fits_of_records
  simpa [generated,payload,Material.view] using emitted_records (nameAt names) t emptyNames 0

private theorem weaken {F : CNF ℕ} (h : Fits S F) (e:S≤N) : Fits N F :=
  ⟨h.1.trans e,fun c hc=>(h.2 c hc).trans e⟩

/-- L counts the actual input spelling. The term counts all node and boundary
slots, and each independently supplied name contributes its length in bits. -/
def extent (x : Word) (t : Term 0 0) (names : Array ℕ) :=
  x.length + footprint t + names.size + nameBits names + 2

/-- A fixed polynomial, defined compositionally to keep the two levels of
two-way membership explicit. No projection of the SAT table occurs here. -/
def setupBudget (S : ℕ) :=
  18*(S+1)^4+S+2 + S+2 + 4*(2*S+1) + uniqueCost S S +
  S*nodeBudget S + compareCost S (compareCost S (S+1)) + 2

theorem validate_work (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (validate x t names).work ≤ setupBudget (extent x t names) := by
  let S:=extent x t names
  have file : x.length ≤ S := by dsimp [S,extent]; omega
  have chart : footprint t≤S := by dsimp [S,extent]; omega
  have n : Work.nodes t≤S := (stored_nodes_le t).trans chart
  have l : names.size≤S := by dsimp [S,extent]; omega
  have p : price x.length names≤S := by dsimp [S,extent,price]; omega
  have parser:(ClauseLocalBlocks.parseNames x).work*(x.length+1)≤18*(S+1)^4 := calc
    _ ≤ 18*(S+1)^3*(S+1) := by gcongr; exact (ClauseLocalBlocks.parseNames_work x).trans (by gcongr)
    _ = _ := by ring
  change _ ≤ setupBudget S
  cases raw:HistoryCNF.parse x with
  | none=>
    simp only [validate,ClauseLocalBlocks.parseNames_value,raw,setupBudget]; omega
  | some F=>
    by_cases count:names.size=slots t
    · have a:=(unique_work (price x.length names) names.toList S (by simpa using l)).trans
          (show uniqueCost S (price x.length names)≤uniqueCost S S by unfold uniqueCost; gcongr)
      have b:=(emit_work (nameAt names) t emptyNames 0 S chart).trans (Nat.mul_le_mul_right _ n)
      have c:=(compare_work (price x.length names) S F (generated t names) (weaken (parsed_fit x F raw) file)
        (weaken (emitted_fit t names) chart)).trans (show compareCost S (compareCost S (price x.length names+1))
          ≤compareCost S (compareCost S (S+1)) by unfold compareCost; gcongr)
      simp only [validate,ClauseLocalBlocks.parseNames_value,raw,matchTerm,size_value,count,if_true,
        size_work,checkNames,emit_value,setupBudget]
      unfold generated at c; omega
    · simp only [validate,ClauseLocalBlocks.parseNames_value,raw,matchTerm,size_value,count,if_false,
        size_work,setupBudget]
      omega

def checkedReport (x : Word) (t : Term 0 0) (names : Array ℕ) : Job (Option Bool) :=
  let ok:=validate x t names
  if ok.value then
    let r:=Work.read t
    ⟨some r.value,ok.work+r.work+1⟩
  else ⟨none,ok.work+1⟩

theorem checkedReport_value (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (checkedReport x t names).value=
      (if names.size=slots t then check x (proposal t names) else none) := by
  cases raw:HistoryCNF.parse x with
  | none=>
    have bad:¬(validate x t names).value=true:=by simp [validate_iff,raw]
    simp [checkedReport,bad,check,raw]
  | some f=>
    by_cases size:names.size=slots t
    · by_cases good:accepts (proposal t names) f=true
      · have ok:=(validate_iff x t names).mpr ⟨size,f,raw,good⟩
        simp [checkedReport,ok,size,check,raw,good,Work.read_value]
        rfl
      · have bad:¬(validate x t names).value=true:=by simp [validate_iff,raw,good]
        simp [checkedReport,bad,size,check,raw,good]
    · have bad:¬(validate x t names).value=true:=by simp [validate_iff,size]
      simp [checkedReport,bad,size]

theorem output_sound (x : Word) (t : Term 0 0) (names : Array ℕ) (b : Bool)
    (got : (checkedReport x t names).value=some b) : b=HistoryCNF.binarySATLanguage x := by
  rw [checkedReport_value] at got; split at got
  · exact checked x _ b got
  · contradiction

theorem checkedReport_work (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (checkedReport x t names).work ≤ setupBudget (extent x t names)+
      (if (validate x t names).value then Work.nodes t*Work.nodeCost (Work.width t)+18 else 0)+1 := by
  have prep:=validate_work x t names
  have data:=Work.read_work t
  cases good:(validate x t names).value <;> simp only [checkedReport,good,Bool.false_eq_true,if_false,if_true] <;> omega

theorem setupBudget_mono (h:S≤T) : setupBudget S≤setupBudget T := by
  unfold setupBudget compareCost uniqueCost nodeBudget; gcongr

theorem setupBudget_polynomial (S : ℕ) : setupBudget S≤1024*(S+2)^5 := by
  unfold setupBudget compareCost uniqueCost nodeBudget
  ring_nf
  omega

theorem validate_polynomial (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (validate x t names).work ≤ 1024*(extent x t names+2)^5 :=
  (validate_work x t names).trans (setupBudget_polynomial _)

end PhysicalPnp.IncidenceBag.Formula.Setup
