import PhysicalPnp.PaddedOracleNative
import PhysicalPnp.OraclePhysicalPrefix

/-! Common transition rules and identical finite oracle bit observations
are compatible with opposite comparisons of the relative classes. -/
namespace PhysicalPnp.PaddedOracle

open OraclePhysical
open UniqueProbeTranscript (Tree)

theorem opposite_after (B : ℕ) :
    ∃ a b : Memory, (∀ w : Word, w.length ≤ B → a w = b w) ∧
      EqualClasses a ∧ Sparse b ∧ Native.InNP b (language b) ∧ ¬Native.InP b (language b) := by
  obtain ⟨a, first, collapse⟩ := collapse_extending B (fun _ => false)
  obtain ⟨b, sparse, second, np, hard⟩ := Native.sparse_separation_after B
  exact ⟨a,b, fun w h => (first w h).trans (second w h).symm, collapse,sparse,np,hard⟩

def observedLength (tests : List (Tree Word Bool)) (base : Memory) : ℕ :=
  (tests.flatMap (fun tree => tree.trace base)).toFinset.sup (fun p => p.1.length)

theorem replay_finite (tests : List (Tree Word Bool)) (base other : Memory)
    (same : ∀ w : Word, w.length ≤ observedLength tests base → other w = base w)
    (tree : Tree Word Bool) (selected : tree ∈ tests) :
    tree.trace other = tree.trace base ∧ tree.run other = tree.run base := by
  apply preserves_experiment (observedLength tests base) base other same tree
  intro w r mem
  have recorded : (w,r) ∈ tests.flatMap (fun t => t.trace base) :=
    List.mem_flatMap.mpr ⟨tree, selected, mem⟩
  exact Finset.le_sup (f := fun p : Word × Bool => p.1.length)
    (List.mem_toFinset.mpr recorded)

/-- Even after arbitrary finite measurements have been performed on an
arbitrary supplied memory, both continuations preserve every actual address,
reply sequence, stopping time and output of those adaptive experiments. -/
theorem common_experiments (base : Memory) (tests : List (Tree Word Bool)) :
    ∃ a b : Memory, EqualClasses a ∧ ¬EqualClasses b ∧
      ∀ tree ∈ tests, (tree.trace a = tree.trace base ∧ tree.run a = tree.run base) ∧
        (tree.trace b = tree.trace base ∧ tree.run b = tree.run base) := by
  let B := observedLength tests base
  obtain ⟨a, keepA, collapse⟩ := collapse_extending B base
  obtain ⟨b, keepB, _, np, hard⟩ := Native.separation_any_prefix B base
  refine ⟨a,b,collapse, fun eq => hard ((eq _).mpr np), ?_⟩
  intro tree mem
  exact ⟨replay_finite tests base a keepA tree mem, replay_finite tests base b keepB tree mem⟩

theorem no_oracle_test (test : Tree Word Bool) : ¬ ∀ a : Memory, test.run a = true ↔ EqualClasses a := by
  intro perfect
  obtain ⟨a,b, collapse, separation, same⟩ := common_experiments (fun _ => false) [test]
  have yes := (perfect a).mpr collapse
  have pair := same test List.mem_cons_self
  have match_ := pair.1.2.trans pair.2.2.symm
  exact separation ((perfect b).mp (match_.symm.trans yes))

end PhysicalPnp.PaddedOracle
