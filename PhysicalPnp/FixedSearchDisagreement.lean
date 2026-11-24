import PhysicalPnp.FixedSearchPortClock

/-! An exact description of the open physical obstruction in terms of
individual predictions on ordinary binary SAT files. Fixing a proposed
witness writes its complete list of questions without running any guest. -/
namespace PhysicalPnp.FixedSearch.Disagreement

open Std.Sat

/-- A witness specifies the hypothetical false-pin question at each
position and the reply that makes the search keep that bit. -/
def questions (v : Fin d → Bool) (F : CNF (Fin d)) : List (Fin d) → List (Word × Bool)
  | [] => []
  | i::is => (HistoryCNF.serialize (pin F i false),!v i)::questions v (pin F i (v i)) is

@[simp] theorem question_count (v : Fin d → Bool) (F : CNF (Fin d)) (is : List (Fin d)) :
    (questions v F is).length=is.length := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih => simp [questions,ih]

theorem question_bound (v : Fin d → Bool) (F : CNF (Fin d)) (is : List (Fin d))
    (z : Word × Bool) (mem : z∈questions v F is) :
    z.1.length≤1+(2*d.size+3)*(LocalCNF.records F+2*is.length) := by
  induction is generalizing F with
  | nil => simp [questions] at mem
  | cons i is ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · apply (HistoryCNF.serialize_length _).trans
      rw [records_pin,List.length_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    · apply (ih _ later).trans
      rw [records_pin,List.length_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- All the predicted bits agree with a given witness exactly when the
adaptive search follows that witness from start to finish. -/
theorem path_iff (ask : Word → Bool) (v : Fin d → Bool) (F : CNF (Fin d)) (is : List (Fin d)) :
    (choose ask F is).bits=is.map v ↔
      ∀ z∈questions v F is,ask z.1=z.2 := by
  induction is generalizing F with
  | nil => simp [choose,questions]
  | cons i is ih =>
    let q := HistoryCNF.serialize (pin F i false)
    change (!(ask q))::(choose ask (pin F i (!(ask q))) is).bits=v i::is.map v ↔ _
    rw [List.cons.injEq]
    constructor
    · rintro ⟨bit,rest⟩ z hz
      rw [bit] at rest
      rcases List.mem_cons.mp hz with rfl | tail
      · simpa [q] using congrArg Bool.not bit
      · exact (ih (pin F i (v i))).mp rest z tail
    · intro all
      have head : ask q= !v i := all _ (List.mem_cons_self ..)
      have bit : (!(ask q))=v i := by simp [head]
      refine ⟨bit,?_⟩
      rw [bit,ih]
      exact fun z hz=>all z (List.mem_cons_of_mem _ hz)

/-- On a successfully parsed file there is a checked hit precisely when
one satisfying assignment has no wrong reply anywhere on its own path. -/
theorem trial_iff (ask : Word → Bool) {x : Word} {p : SpectralRawFormula.Packed}
    (parsed : SpectralRawFormula.parse x=some p) :
    (trial ask x).isSome=true ↔ ∃v : Fin p.names.length → Bool,
      p.formula.eval v=true ∧ ∀z∈questions v p.formula (List.finRange p.names.length),ask z.1=z.2 := by
  let path := (choose ask p.formula (List.finRange p.names.length)).bits
  have full : path.length=p.names.length := by simpa [path] using (counts ask p.formula (List.finRange p.names.length)).1
  constructor
  · intro yes
    have good : p.formula.eval (assignment path)=true := by simpa [trial,parsed,path] using yes
    refine ⟨assignment path,good,(path_iff ..).mp ?_⟩
    change path=_
    rw [←List.ofFn_eq_map]
    apply List.ext_getElem
    · simpa using full
    · intro i hi hj
      simp [assignment,List.getElem?_eq_getElem hi]
  · rintro ⟨v,good,agree⟩
    have hits := (path_iff ..).mpr agree
    rw [←List.ofFn_eq_map] at hits
    simp [trial,parsed,hits,good]

/-- Every earlier catalog entry must miss *each* satisfying assignment
somewhere. Each list of tests depends only on that one assignment and
the parsed file, so it can be specified independently of all programs. -/
theorem miss_iff {x : Word} {p : SpectralRawFormula.Packed} (parsed : SpectralRawFormula.parse x=some p) (t : ℕ) :
    search t x=none ↔ ∀ u≤t, ∀ i≤u, ∀ v : Fin p.names.length → Bool, p.formula.eval v=true →
      ∃z∈questions v p.formula (List.finRange p.names.length),(Program.answer (catalog i) u z.1)≠z.2 := by
  classical
  constructor
  · intro miss u hu i hi v good
    by_contra! all
    have hit := (trial_iff _ parsed).mpr ⟨v,good,all⟩
    have yes := (search_hits t x).mpr ⟨u,hu,(stage_hits u x).mpr ⟨i,hi,hit⟩⟩
    simp [miss] at yes
  · intro blocked
    cases out : search t x with
    | none => rfl
    | some w =>
      obtain ⟨u,hu,stageHit⟩ := (search_hits t x).mp (by simp [out])
      obtain ⟨i,hi,hit⟩ := (stage_hits u x).mp stageHit
      obtain ⟨v,good,agree⟩ := (trial_iff _ parsed).mp hit
      obtain ⟨z,hz,wrong⟩ := blocked u hu i hi v good
      exact False.elim (wrong (agree z hz))

/-- For each polynomial, one satisfiable file defeats every program tried
and every satisfying assignment by at least one wrong binary reply. -/
def Obstruction : Prop := ∀r : Polynomial ℕ, ∃ (x : Word) (p : SpectralRawFormula.Packed),
    SpectralRawFormula.parse x=some p ∧ (∃ v,p.formula.eval v=true) ∧
    ∀ u≤r.eval x.length, ∀i≤u, ∀ v : Fin p.names.length → Bool, p.formula.eval v=true →
      ∃z∈questions v p.formula (List.finRange p.names.length),(Program.answer (catalog i) u z.1)≠z.2

theorem stages_iff : Obstruction ↔
    ∀r : Polynomial ℕ, ∃x : Word, HistoryCNF.BinarySAT x ∧ search (r.eval x.length) x=none := by
  constructor
  · intro obstruct r
    obtain ⟨x,p,parsed,good,all⟩ := obstruct r
    exact ⟨x,(SpectralRawFormula.parse_sat x).mpr ⟨p,parsed,good⟩,(miss_iff parsed _).mpr all⟩
  · intro misses r
    obtain ⟨x,yes,miss⟩ := misses r
    obtain ⟨p,parsed,good⟩ := (SpectralRawFormula.parse_sat x).mp yes
    exact ⟨x,p,parsed,good,(miss_iff parsed _).mp miss⟩

/-- These same disagreements exactly characterize the superpolynomial
record criterion on the fixed noisy 956-port processor. -/
theorem ports_iff (ok : e+s≤239) : Obstruction ↔
    ∀r : Polynomial ℕ, ∃x : Word,HistoryCNF.BinarySAT x ∧ ∀b : PhysicalRace.Bench e s, ∀t : ℕ,
      (PhysicalRace.record b t x).1.isSome=true → r.eval x.length<(PhysicalRace.record b t x).2 :=
  stages_iff.trans (PhysicalRace.stage_iff_ports ok)

theorem separates (obstruct : Obstruction) : ¬PEqualsNP := misses_separate (stages_iff.mp obstruct)

end PhysicalPnp.FixedSearch.Disagreement
