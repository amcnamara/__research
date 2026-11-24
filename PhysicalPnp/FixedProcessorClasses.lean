import PhysicalPnp.FixedProgramSimulation
import PhysicalPnp.ConeLoaderComparison
import PhysicalPnp.HistoryWriterReduction

/-! Decision and verification on one fixed 1020-port rule, with the specific
finite initial images from the cone compiler. Each language fixes its
guest table and polynomial logical deadline for all words. -/
namespace PhysicalPnp.FixedProgramRobust

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Trajectory)
open FixedProgram.Cone (seed deadline rail)

def Observes (e s : ℕ) (D : LocalDevice) (idx : D.State ≃ Fin k) (x w : Word) (d : ℕ) (b : Bool) : Prop :=
  ∀ history : ℕ → ℤ → Cells 1020,
    Trajectory e s (portCode ∘ seed D idx x w d) (step s) history →
    read s (history (deadline k d) 0) = b

theorem observes_iff (e s : ℕ) (ok : e+s ≤ 255) (D : LocalDevice) (idx : D.State ≃ Fin k)
    (x w : Word) (d : ℕ) (b : Bool) :
    Observes e s D idx x w d b ↔ D.read (evolve D.tick (Verification.loadPair D x w) d 0) = b := by
  constructor
  · intro all
    have h := clean_history e s (portCode ∘ seed D idx x w d)
    exact (verdict e s ok D idx x w d _ h).symm.trans (all _ h)
  · intro yes h legal
    exact (verdict e s ok D idx x w d h legal).trans yes

def PreparedP (e s : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (k : ℕ) (idx : D.State ≃ Fin k) (p : Polynomial ℕ),
    ∀ x : Word, Observes e s D idx x [] (p.eval x.length) (L x)

def PreparedNP (e s : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (k : ℕ) (idx : D.State ≃ Fin k) (bound p : Polynomial ℕ),
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ bound.eval x.length ∧
      Observes e s D idx x w (p.eval x.length) true

theorem preparedP_iff (e s : ℕ) (ok : e+s ≤ 255) (L : Language) : PreparedP e s L ↔ InP L := by
  rw [←inLocalP_iff_inP]
  constructor
  · rintro ⟨D,k,idx,p,all⟩
    exact ⟨D,p,fun x => (observes_iff e s ok D idx x [] _ _).mp (all x)⟩
  · rintro ⟨D,p,all⟩
    letI := D.finiteState
    let idx := Fintype.equivFin D.State
    exact ⟨D,_,idx,p,fun x => (observes_iff e s ok D idx x [] _ _).mpr (all x)⟩

theorem preparedNP_iff (e s : ℕ) (ok : e+s ≤ 255) (L : Language) : PreparedNP e s L ↔ InNP L := by
  rw [←inLocalNP_iff_inNP]
  constructor
  · rintro ⟨D,k,idx,bound,p,all⟩
    exact ⟨D,bound,p,fun x => by simpa only [observes_iff e s ok] using all x⟩
  · rintro ⟨D,bound,p,all⟩
    letI := D.finiteState
    let idx := Fintype.equivFin D.State
    exact ⟨D,_,idx,bound,p,fun x => by simpa only [observes_iff e s ok] using all x⟩

theorem prepared_sat_iff (e s : ℕ) (ok : e+s ≤ 255) :
    PreparedP e s HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (preparedP_iff e s ok _).trans HistoryWriter.Reduction.raw_sat_iff

theorem classes (e s : ℕ) (ok : e+s ≤ 255) :
    (∀ L, PreparedP e s L ↔ PreparedNP e s L) ↔ PEqualsNP := by
  simp only [preparedP_iff e s ok,preparedNP_iff e s ok,PEqualsNP]

noncomputable def physicalClock (k : ℕ) (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (4096*(k+1)^8)*(p+1)^3

theorem physical_resources (k : ℕ) (p : Polynomial ℕ) (n : ℕ) :
    deadline k (p.eval n) ≤ (physicalClock k p).eval n ∧
    (rail k (p.eval n)).length ≤ (physicalClock k p).eval n := by
  simpa [physicalClock] using FixedProgram.Cone.cubic k (p.eval n)

end PhysicalPnp.FixedProgramRobust
