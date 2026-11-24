import PhysicalPnp.FixedSearchPins
import PhysicalPnp.FixedSearchProgram
import PhysicalPnp.OracleCantorWeights
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.FiniteObservation
import PhysicalPnp.BackgroundAdvice

/-! One fixed search over ordinary finite programs. At stage u the first
u+1 programs each get u simulated tape steps per pinned SAT question.
The first independently verified assignment is retained forever. -/
namespace PhysicalPnp.FixedSearch

open private eval_grows from PhysicalPnp.BackgroundAdvice

def constant (bit : Bool) : Machine := ⟨0,0,fun _ sym => ⟨.stay,.halt bit,sym⟩⟩

def catalog : ℕ → Program.Table
  | 0 => Program.source (constant false)
  | 1 => Program.source (constant true)
  | i+2 => Program.decode (OracleCantorCode.unrank i)

def index (M : Machine) := OracleCantorCode.rank (Program.spelling (Program.source M))+2

theorem catalog_index (M : Machine) : catalog (index M) = Program.source M := by
  simp [catalog,index,OracleCantorCode.unrank_rank]

def stage (u : ℕ) (x : Word) : Option Word :=
  (List.range (u+1)).findSome? fun i => trial (Program.answer (catalog i) u) x

def search (t : ℕ) (x : Word) : Option Word :=
  (List.range (t+1)).findSome? fun u => stage u x

theorem stage_hits (u : ℕ) (x : Word) : (stage u x).isSome = true ↔
    ∃ i ≤ u, (trial (Program.answer (catalog i) u) x).isSome = true := by
  simp [stage,Nat.lt_succ_iff]

theorem search_hits (t : ℕ) (x : Word) : (search t x).isSome = true ↔
    ∃ u ≤ t, (stage u x).isSome = true := by
  simp [search,Nat.lt_succ_iff]

theorem persistent {t v : ℕ} (later : t ≤ v) (x : Word) (hit : (search t x).isSome = true) :
    (search v x).isSome = true := by
  obtain ⟨u,bound,ok⟩ := (search_hits t x).mp hit
  exact (search_hits v x).mpr ⟨u,bound.trans later,ok⟩

theorem checked {t : ℕ} {x bits : Word} (hit : search t x = some bits) :
    ∃ p, SpectralRawFormula.parse x = some p ∧ bits.length = p.names.length ∧
      p.formula.eval (assignment bits) = true := by
  obtain ⟨u,_,hu⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some hu
  exact sound _ hi

theorem yes_of_hit {t : ℕ} {x : Word} (hit : (search t x).isSome = true) : HistoryCNF.BinarySAT x := by
  obtain ⟨bits,found⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨p,parsed,_,ok⟩ := checked found
  exact (SpectralRawFormula.parse_sat x).mpr ⟨p,parsed,assignment bits,ok⟩

/-- A single sufficient finite stage for each correct bounded competitor.
Only correctness on files no longer than the concrete query bound is used. -/
theorem competes (M : Machine) (x : Word) (u : ℕ) (listed : index M ≤ u)
    (correct : ∀ y : Word, y.length ≤ querySize x.length →
      (M.run (M.initial y []) u).control = .halt (HistoryCNF.binarySATLanguage y))
    (yes : HistoryCNF.BinarySAT x) : (stage u x).isSome = true := by
  apply (stage_hits u x).mpr
  refine ⟨index M,listed,complete _ x ?_ yes⟩
  intro y size
  rw [catalog_index,Program.answer,Program.native,correct y size]
  cases HistoryCNF.binarySATLanguage y <;> rfl

noncomputable def queryPolynomial : Polynomial ℕ := 1+(2*Polynomial.X+3)*(3*Polynomial.X)

@[simp] theorem queryPolynomial_eval (n : ℕ) : queryPolynomial.eval n = querySize n := by
  simp [queryPolynomial,querySize]

noncomputable def deadline (M : Machine) (p : Polynomial ℕ) :=
  Polynomial.C (index M) + p.comp queryPolynomial

theorem deadline_eval (M : Machine) (p : Polynomial ℕ) (n : ℕ) :
    (deadline M p).eval n = index M + p.eval (querySize n) := by simp [deadline]

theorem dominates (M : Machine) (p : Polynomial ℕ)
    (solver : ∀ y : Word, (M.run (M.initial y []) (p.eval y.length)).control =
      .halt (HistoryCNF.binarySATLanguage y)) (x : Word) (u : ℕ) (late : (deadline M p).eval x.length ≤ u) :
    (search u x).isSome = true ↔ HistoryCNF.BinarySAT x := by
  refine ⟨yes_of_hit,fun yes => (search_hits u x).mpr ⟨u,le_rfl,?_⟩⟩
  rw [deadline_eval] at late
  refine competes M x u (by omega) (fun y size => ?_) yes
  apply M.halt_persists _ _ (solver y)
  exact (eval_grows p size).trans ((Nat.le_add_left _ (index M)).trans late)

theorem deadline_of_equality (equal : PEqualsNP) :
    ∃ p : Polynomial ℕ, ∀ x : Word, (search (p.eval x.length) x).isSome = true ↔ HistoryCNF.BinarySAT x := by
  obtain ⟨M,p,solver⟩ := HistoryWriter.Reduction.raw_sat_iff.mpr equal
  exact ⟨deadline M p,fun x => dominates M p solver x _ le_rfl⟩

/-- A superpolynomial delay on this *one fixed executable search*
suffices for ordinary separation. Every obstruction is a satisfiable file. -/
theorem misses_separate (miss : ∀ p : Polynomial ℕ, ∃ x : Word,
    HistoryCNF.BinarySAT x ∧ search (p.eval x.length) x = none) : ¬PEqualsNP := by
  intro equal
  obtain ⟨p,correct⟩ := deadline_of_equality equal
  obtain ⟨x,yes,late⟩ := miss p
  have hit := (correct x).mpr yes
  simp [late] at hit

theorem querySize_mono : Monotone querySize := by
  intro a b h
  unfold querySize
  gcongr

/-- At each finite input horizon there is a stage that returns checked
assignments for *all* satisfiable inputs up to that length. -/
theorem finite_horizon (n : ℕ) : ∃ t : ℕ, ∀ x : Word, x.length ≤ n →
    ((search t x).isSome = true ↔ HistoryCNF.BinarySAT x) := by
  obtain ⟨M,exactTable⟩ := FiniteObservation.finite_observation_linear HistoryCNF.binarySATLanguage (querySize n)
  let t := index M + querySize n + 1
  refine ⟨t,fun x size => ⟨yes_of_hit,fun yes => (search_hits t x).mpr ⟨t,le_rfl,?_⟩⟩⟩
  refine competes M x t (by dsimp [t]; omega) (fun y short => ?_) yes
  have small := short.trans (querySize_mono size)
  have ok := M.halt_persists _ (show y.length+1 ≤ t by dsimp [t]; omega) (exactTable y)
  simpa [FiniteObservation.truncated,small] using ok

/-- A hypothetical obstruction survives deleting all words below any
chosen length. A finite table catches all the discarded words at once. -/
theorem cofinal_misses_iff :
    (∀ p : Polynomial ℕ, ∃ x : Word, HistoryCNF.BinarySAT x ∧ search (p.eval x.length) x = none) ↔
    (∀ p : Polynomial ℕ, ∀ B : ℕ, ∃ x : Word, B < x.length ∧ HistoryCNF.BinarySAT x ∧
      search (p.eval x.length) x = none) := by
  constructor
  · intro misses p B
    obtain ⟨t,small⟩ := finite_horizon B
    obtain ⟨x,yes,late⟩ := misses (p + Polynomial.C t)
    simp only [Polynomial.eval_add,Polynomial.eval_C] at late
    have absent : (search (p.eval x.length + t) x).isSome = false := by simp [late]
    have excludes (s : ℕ) (le : s ≤ p.eval x.length + t) : search s x = none := by
      cases h : search s x with
      | none => rfl
      | some w =>
        have h' := persistent le x (by simp [h])
        simp [absent] at h'
    refine ⟨x,?_,yes,excludes _ (by omega)⟩
    by_contra! short
    have hit := (small x short).mpr yes
    simp [excludes t (by omega)] at hit
  · intro misses p
    obtain ⟨x,_,yes,late⟩ := misses p 0
    exact ⟨x,yes,late⟩

end PhysicalPnp.FixedSearch
