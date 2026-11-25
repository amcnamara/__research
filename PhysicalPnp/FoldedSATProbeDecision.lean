import PhysicalPnp.FoldedSATProbeFiles
import PhysicalPnp.FoldedSATProbeCenters
import PhysicalPnp.FoldedSATProbeTree
import PhysicalPnp.UniqueProbeTranscript

/-! Exact and randomized query lower bounds for the existence decision.
Every query returns the entire exact vector at any real point selected by
the reader. The datasource for the tree is the field of an original CNF. -/

namespace PhysicalPnp.FoldedSAT.Probe

open CubeFaceZero
open ProbeFiles (Signs)
open UniqueProbeTranscript (Tree Mixture)

noncomputable section

abbrev Response := Fin 3 → ℝ
abbrev Reader := Tree (Cube 3) Response
def fromFile (w : Word) := device (RobustWitness.load w).source

theorem from_word (s : Signs (n+1)) (b : Bool) : fromFile (ProbeFiles.word s b) =
    device (ProbeFiles.formula s b) :=
  congrArg (fun board : RobustWitness.Board => device board.source) (ProbeFiles.board s b)

theorem common_no (s : Signs (n+1)) : fromFile (ProbeFiles.word s false) = baseline (n+1) := by
  rw [from_word]
  funext x
  apply common_answer
  exact Bool.eq_false_iff.mpr (by simp [ProbeFiles.eval_iff])

theorem common_yes (s : Signs (n+1)) (x : Cube 3) (away : key (n+1) x ≠ s) :
    fromFile (ProbeFiles.word s true) x = baseline (n+1) x := by
  rw [from_word]
  apply common_answer
  exact Bool.eq_false_iff.mpr (by simp [ProbeFiles.eval_iff,away])

def Correct (n : ℕ) (T : Reader) : Prop :=
  ∀ (s : Signs (n+1)) (b : Bool), T.run (fromFile (ProbeFiles.word s b)) = b

/-- The hard run is a genuine unsatisfiable file, including when both
polarities of every source name are known to be available in the promise. -/
theorem decision_lower (T : Reader) (correct : Correct n T) (s : Signs (n+1)) :
    2^(n+1) ≤ T.cost (fromFile (ProbeFiles.word s false)) := by
  rw [common_no]
  have no : T.run (baseline (n+1)) = false := common_no s ▸ correct s false
  simpa [Signs] using ProbeTree.total_key_lower (key (n+1)) (baseline (n+1))
    (fun t => fromFile (ProbeFiles.word t true)) common_yes T no (fun t => correct t true)

/-- The reader need only halt on the promise. Off-promise executions can
diverge and the accepting times may differ for all hidden signs. -/
theorem halting_lower {Q : Type*} (step : ProbeTree.Step Q (Cube 3) Response) (q : Q)
    (s : Signs (n+1)) (cost : ℕ)
    (no : ProbeTree.Halts step (fromFile (ProbeFiles.word s false)) q cost false)
    (yes : ∀ u : Signs (n+1), ∃ t, ProbeTree.Halts step (fromFile (ProbeFiles.word u true)) q t true) :
    2^(n+1) ≤ cost := by
  rw [common_no] at no
  simpa [Signs] using ProbeTree.finite_baseline_lower (fun x => some (key (n+1) x))
    (baseline (n+1)) (fun u => fromFile (ProbeFiles.word u true))
    (fun u x away => common_yes u x (fun eq => away (congrArg some eq))) step q cost no yes

theorem reader_files (n : ℕ) : Correct n (reader (n+1)) := by
  intro s b
  let F := ProbeFiles.formula s b
  rw [from_word]
  have h := reader_correct F (device F) (by intro x i; simp)
  apply Bool.eq_iff_iff.mpr
  rw [h]
  simp [F,ProbeFiles.eval_iff]

theorem exact_cost (s : Signs (n+1)) :
    (reader (n+1)).cost (fromFile (ProbeFiles.word s false)) = 2^(n+1) :=
  le_antisymm (reader_cost _ _) (decision_lower _ (reader_files _) s)

/-- Uniform worst-case two-thirds correctness for a finite mixture of
adaptive real-query trees forces exponential expected work on any NO file. -/
theorem random_expected {S : Type*} [Fintype S] (M : Mixture S (Cube 3) Response ℝ)
    (s : Signs (n+1)) (no : M.accept (fromFile (ProbeFiles.word s false)) ≤ 1/3)
    (yes : ∀ t : Signs (n+1), 2/3 ≤ M.accept (fromFile (ProbeFiles.word t true))) :
    (2:ℝ)^(n+1)/3 ≤ M.expected (fromFile (ProbeFiles.word s false)) := by
  rw [common_no] at no ⊢
  let cover (x : Cube 3) : Finset (Signs (n+1)) := {key (n+1) x}
  have same (t : Signs (n+1)) (x : Cube 3) (absent : t ∉ cover x) :=
    common_yes t x (fun eq => absent (Finset.mem_singleton.mpr eq.symm))
  simpa [Signs] using UniqueProbeTranscript.mixed_count cover (baseline (n+1))
    (fun t => fromFile (ProbeFiles.word t true)) same (fun _ => by simp [cover]) M no yes

end
end PhysicalPnp.FoldedSAT.Probe
