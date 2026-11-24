import PhysicalPnp.FixedSearchTimedGuest
import PhysicalPnp.FixedProcessorThreshold

/-! Each actual pinned query in the fixed witness search can be run on
the very same 956-port rule. Its program and query image are prepared as
specified by the finite compiler. The meter here charges board ticks
from that image, up to the first independently checked assignment. -/
namespace PhysicalPnp.FixedSearch.PhysicalRace

open FixedProgram.Cone (seed deadline rail)
open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Trajectory)
open FixedProcessorExact (portCode step read)
open TimedGuest (machine)

abbrev Board := ℕ→ℤ→Cells 956

def depth (u : ℕ) := (u+1)+(u+1)+1
def states (i u : ℕ) := (4+(i+5))*(((u+1)*(i+5)+1)+2+1)*2
def ticks (i u : ℕ) := FixedProgram.Cone.deadline (states i u) (depth u)
def bound (t : ℕ) := 4096*(states t t+1)^8*(depth t+1)^3

theorem stateCount (i u : ℕ) : HistoryCNF.siteCount (machine i u)=states i u := rfl

theorem resources {i u t : ℕ} (listed : i≤u) (within : u≤t) :
    ticks i u ≤ bound t ∧ (rail (states i u) (depth u)).length ≤ bound t := by
  have slot := listed.trans within
  have count : (u+1)*(i+5) ≤ (t+1)*(t+5) := Nat.mul_le_mul (by omega) (by omega)
  have height : states i u ≤ states t t := by
    unfold states
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have time : depth u ≤ depth t := by unfold depth; omega
  have cost := FixedProgram.Cone.cubic (states i u) (depth u)
  have cap : 4096*(states i u+1)^8*(depth u+1)^3 ≤ bound t := by unfold bound; gcongr
  exact ⟨cost.1.trans cap,cost.2.trans cap⟩

def loaded (i u : ℕ) (q : Word) := portCode ∘ seed (machine i u).device (HistoryCNF.siteIndex _) q [] (depth u)

def Legal (e s i u : ℕ) (q : Word) (b : Board) :=
  Trajectory e s (loaded i u q) (step s) b

structure Bench (e s : ℕ) where
  history : ℕ→ℕ→Word→Board
  legal : ∀i u q, Legal e s i u q (history i u q)

def clean (e s : ℕ) : Bench e s where
  history i u q := evolve (step s) (loaded i u q)
  legal i u q := by
    have refl (a : Cells 956) : HistoryBoundaryCodeNoise.Received e s a a := by
      simp [HistoryBoundaryCodeNoise.Received,HistoryBoundaryCodeNoise.directed]
    exact ⟨fun _=>refl _,fun _ _=>refl _⟩

def ask (b : Bench e s) (i u : ℕ) (q : Word) := FixedProcessorExact.read s (b.history i u q (ticks i u) 0)

set_option maxRecDepth 4096 in
theorem ask_eq (ok : e+s≤239) (b : Bench e s) (i u : ℕ) (q : Word) :
    ask b i u q = Program.answer (catalog i) u q := by
  let M := machine i u
  have hw := FixedProcessorExact.verdict e s ok M.device (HistoryCNF.siteIndex M) q [] (depth u)
    (b.history i u q) (b.legal i u q)
  refine hw.trans ?_
  rw [Verification.machine_load_pair]
  exact M.origin_output q [] (u+1) _ (TimedGuest.native i u q)

def attemptAt (price : ℕ→ℕ→ℕ) (b : Bench e s) (i u : ℕ) (x : Word) : Option Word × ℕ :=
  (trial (ask b i u) x, match SpectralRawFormula.parse x with
    | none => 0
    | some p => p.names.length*price i u)

theorem attempt_charge (price : ℕ→ℕ→ℕ) (b : Bench e s) (i u : ℕ) (x : Word) {p : SpectralRawFormula.Packed}
    (parsed : SpectralRawFormula.parse x=some p) :
    (attemptAt price b i u x).2 = (choose (ask b i u) p.formula (List.finRange p.names.length)).queries.length*price i u := by
  simp only [attemptAt,parsed,(counts ..).2,List.length_finRange]

/-- Stop the instant the original assignment check succeeds. -/
def measure (price : ℕ→ℕ→ℕ) (b : Bench e s) (t : ℕ) (x : Word) :=
  Work.seek (fun u=>Work.seek (fun i=>attemptAt price b i u x) (List.range (u+1))) (List.range (t+1))

def measured (b : Bench e s) (t : ℕ) (x : Word) := measure ticks b t x

theorem measure_agrees (price : ℕ→ℕ→ℕ) (ok : e+s≤239) (b : Bench e s) (t : ℕ) (x : Word) :
    (measure price b t x).1=search t x := by
  have same (i u : ℕ) : ask b i u=Program.answer (catalog i) u := funext (ask_eq ok b i u)
  simp [measure,Work.seek_result,attemptAt,same,search,stage]

theorem agrees (ok : e+s≤239) (b : Bench e s) (t : ℕ) (x : Word) :
    (measured b t x).1=search t x := measure_agrees ticks ok b t x

theorem measure_bound (b : Bench e s) (t : ℕ) (x : Word) (price : ℕ→ℕ→ℕ) (cap : ℕ)
    (room : ∀i u, i≤u → u≤t → price i u≤cap) :
    (measure price b t x).2 ≤ (t+1)^2*x.length*cap := by
  have round (u : ℕ) (hu : u∈List.range (t+1)) :
      (Work.seek (fun i=>attemptAt price b i u x) (List.range (u+1))).2 ≤ (t+1)*(x.length*cap) := by
    have time := Nat.le_of_lt_succ (List.mem_range.mp hu)
    have one (i : ℕ) (hi : i∈List.range (u+1)) : (attemptAt price b i u x).2 ≤ x.length*cap := by
      cases h : SpectralRawFormula.parse x with
      | none => simp [attemptAt,h]
      | some p =>
        simp only [attemptAt,h]
        exact Nat.mul_le_mul (SpectralRawFormula.parameter_bounds x p h).1
          (room i u (Nat.le_of_lt_succ (List.mem_range.mp hi)) time)
    exact (Work.seek_bound _ _ _ one).trans (Nat.mul_le_mul_right _ (by simpa using time))
  have worked := Work.seek_bound _ _ _ round
  simpa [measure,pow_two,Nat.mul_assoc] using worked

/-- Board ticks begin on the loaded image. Rail installation and query
assembly are external to this clock. -/
theorem board_ticks (b : Bench e s) (t : ℕ) (x : Word) :
    (measured b t x).2 ≤ (t+1)^2*x.length*bound t :=
  measure_bound b t x _ _ (fun _ _ hi hu=>(resources hi hu).1)

/-- A clock-by-clock witness failure on the specified noisy processor would
transfer to an ordinary class separation, even if the fault history varies
with the proposed clock and input. -/
theorem physical_misses_separate (ok : e+s≤239) (fails : ∀p : Polynomial ℕ,
    ∃x : Word, HistoryCNF.BinarySAT x ∧ ∃b : Bench e s,(measured b (p.eval x.length) x).1=none) :
    ¬PEqualsNP := by
  apply misses_separate
  intro p
  obtain ⟨x,yes,b,miss⟩ := fails p
  exact ⟨x,yes,(agrees ok b _ x).symm.trans miss⟩

end PhysicalPnp.FixedSearch.PhysicalRace
