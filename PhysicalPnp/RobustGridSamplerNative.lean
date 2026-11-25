import PhysicalPnp.RobustGridSampler
import PhysicalPnp.RobustGridSamplerNativeLoop
import PhysicalPnp.HistoryWriterReduction

/-! Ordinary single-head consequences for a fixed-dimensional geometric
presentation of a raw language. Its native hypothesis is a uniform polynomial
point-threshold program. The site enumeration, early exit, public polynomial
initialization and conversion of the complete loop to a one-head machine
are supplied by the construction. -/
namespace PhysicalPnp.RobustGridSampler.Native

open CubeFaceZero (Cube)

noncomputable def levels (d : ℕ) (mesh : Polynomial ℕ) := (mesh+1)^d

@[simp] theorem levels_eval (d : ℕ) (mesh : Polynomial ℕ) (n : ℕ) :
    (levels d mesh).eval n=(mesh.eval n+1)^d := by simp [levels]

/-- The rational measurement at the ordinal held on the input cursor. -/
def pointTest (d : ℕ) (mesh : Polynomial ℕ) (A : (x : Word)→Oracle d c (mesh.eval x.length))
    (x : Word) (j : Fin ((levels d mesh).eval x.length)) : Bool :=
  pass (A x (vertex (Fin.cast (levels_eval d mesh x.length) j)))

theorem pointTest_iff (d : ℕ) (mesh : Polynomial ℕ) (A : (x : Word)→Oracle d c (mesh.eval x.length)) (x : Word) :
    (∃j,pointTest d mesh A x j=true) ↔ (find (A x)).isSome=true := by
  rw [find_iff]
  refine ⟨fun ⟨j,h⟩=>⟨_,h⟩,?_⟩
  rintro ⟨q,h⟩
  refine ⟨Fin.cast (levels_eval d mesh x.length).symm (finFunctionFinEquiv q),?_⟩
  simpa [pointTest,covers] using h

structure Presentation (d c : ℕ) (L : Language) where
  mesh : Polynomial ℕ
  field_ : Word→Cube d→Fin c→ℝ
  modulus : Word→NNReal
  sample : (x : Word)→Oracle d c (mesh.eval x.length)
  positive : ∀x : Word,0<mesh.eval x.length
  lipschitz : ∀x,LipschitzWith (modulus x) (field_ x)
  fine : ∀x,2*(modulus x:ℝ)≤mesh.eval x.length
  accurate : ∀x,Accurate (positive x) (field_ x) (sample x)
  yes : ∀x,L x=true→Root (field_ x)
  no : ∀x,L x=false→Gap (field_ x)

theorem inP [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q] {L : Language}
    (G : Presentation d c L) (P : ShellCursor.Program (Port R) A Q) (time : Polynomial ℕ)
    (timed : Clean P (levels d G.mesh) time (pointTest d G.mesh G.sample)) : InP L := by
  apply ordinary P (levels d G.mesh) time (pointTest d G.mesh G.sample) timed
  intro x
  rw [pointTest_iff]
  cases bit:L x with
  | true=>simp [finds_root (G.positive x) (G.field_ x) (G.lipschitz x) (G.fine x) (G.sample x) (G.accurate x) (G.yes x bit)]
  | false=>simp [rejects_gap (G.positive x) (G.field_ x) (G.sample x) (G.accurate x) (G.no x bit)]

/-- The presentation covers all binary words, including malformed files.
The threshold program has one finite transition table for all files and all
samples. The repository's native Cook--Levin writer supplies the transfer. -/
theorem raw_transfer [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (G : Presentation d c HistoryCNF.binarySATLanguage) (P : ShellCursor.Program (Port R) A Q) (time : Polynomial ℕ)
    (timed : Clean P (levels d G.mesh) time (pointTest d G.mesh G.sample)) : PEqualsNP :=
  HistoryWriter.Reduction.raw_sat_iff.mp (inP G P time timed)

end PhysicalPnp.RobustGridSampler.Native
