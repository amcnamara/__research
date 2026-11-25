import PhysicalPnp.AnchoredWordMesh
import PhysicalPnp.FoldedSATTransfer
import PhysicalPnp.FiniteObservation

/-! The target is a finite mesh on the unit interval, specified by one
bit per cell. Its knots have heights ±2. A polynomial-time ordinary
tape writer producing such a mesh for every folded input would decide SAT. -/
namespace PhysicalPnp.ExplicitZeroTape

open Set

def cells (ys : Word) := Vector.ofFn (false :: ys).get

/-- A blank first cell makes the geometry well-defined even for an empty tape. -/
noncomputable def field (ys : Word) (u : ℝ) :=
  2 * RobustWitness.Mesh.normalized (cells ys) u

def read (ys : Word) : Bool := ys.foldl (· || ·) false

private theorem scan (ys : Word) (b : Bool) :
    ys.foldl (· || ·) b = true ↔ b = true ∨ true ∈ ys := by
  induction ys generalizing b with
  | nil => simp
  | cons a ys ih => simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]; tauto

theorem read_iff (ys : Word) : read ys = true ↔ true ∈ ys := by simp [read, scan]

theorem noisy (ys : Word) (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0:ℝ) 1, |g x - field ys x| ≤ 1) :
    (∃ x ∈ Icc (0:ℝ) 1, g x = 0) ↔ read ys = true := by
  rw [AnchoredWord.robust_flags (cells ys) (by simp) g cont close, read_iff]
  have same : (∃ i, (cells ys).get i = true) ↔ true ∈ false :: ys := by
    have val (i : Fin (false :: ys).length) : (cells ys).get i = (false :: ys).get i := by
      change (Vector.ofFn (false :: ys).get)[i.val] = _
      simp
    simp only [val]
    exact List.mem_iff_get.symm
  simpa using same

/-- The explicit, unperturbed field is itself an allowed observation. -/
theorem continuous (ys : Word) : Continuous (field ys) := by
  unfold field RobustWitness.Mesh.normalized
  exact continuous_const.mul ((RobustWitness.Mesh.continuous _).comp (continuous_const.mul continuous_id))

/-- A compiler may merge or discard individual witnesses. Its entire
obligation is equivalence of the binary decisions, at a fixed error radius. -/
def Faithful (compile : Word → Word) : Prop :=
  ∀ w (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) →
    (∀ x ∈ Icc (0:ℝ) 1, |g x - field (compile w) x| ≤ 1) →
    ((∃ x ∈ Icc (0:ℝ) 1, g x = 0) ↔ CubeFaceZero.Robust 1 (FoldedSAT.device (RobustWitness.load w).source))

theorem faithful_iff (compile : Word → Word) :
    Faithful compile ↔ ∀ w, read (compile w) = HistoryCNF.binarySATLanguage w := by
  constructor
  · intro ok w
    have close (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
        |field (compile w) x - field (compile w) x| ≤ 1 := by simp
    have same := ok w _ (continuous _).continuousOn close
    exact Bool.eq_iff_iff.mpr (((noisy _ _ (continuous _).continuousOn close).symm.trans same).trans
      ((FoldedSAT.raw w).trans (HistoryCNF.binarySATLanguage_correct w).symm))
  · intro same w g cont close
    rw [noisy _ _ cont close, same, HistoryCNF.binarySATLanguage_correct, FoldedSAT.raw]

theorem tape_scan : ∃ M : Machine, ∀ ys : Word,
    (M.run (M.initial ys []) (ys.length+1)).control = .halt (read ys) :=
  FiniteObservation.linear_scanner false (· || ·) id

theorem compiler_solves (compile : Word → Word) (writer : MachineReduction.Writes compile)
    (exact_ : Faithful compile) : PEqualsNP := by
  apply HistoryWriter.Reduction.raw_sat_iff.mp
  have eq : read ∘ compile = HistoryCNF.binarySATLanguage := funext ((faithful_iff _).mp exact_)
  rw [←eq]
  exact MachineReduction.pullback compile writer (FiniteObservation.scanner_inP false (· || ·) id)

end PhysicalPnp.ExplicitZeroTape
