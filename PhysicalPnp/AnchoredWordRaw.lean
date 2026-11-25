import PhysicalPnp.AnchoredWordMesh
import PhysicalPnp.AnchoredWordCNFRaw
import PhysicalPnp.FoldedSAT

/-! Decide the original folded-field question from the input clauses when
the compiler succeeds, and produce an explicit decision-equivalent mesh. -/
namespace PhysicalPnp.AnchoredWord.Raw

open AnchoredWordCNF Set

def read (holes : ℕ) (w : Word) : Option Bool :=
  (load holes w).map fun ⟨n, rs⟩ => !(reachable rs n).isEmpty

theorem read_on (holes : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : load holes w = some ⟨n, rs⟩) :
    read holes w = some true ↔ HistoryCNF.BinarySAT w := by
  rw [read, loaded]
  change some (Bool.not (reachable rs n).isEmpty) = some true ↔ _
  rw [Option.some.injEq, Bool.not_eq_true']
  exact (decision rs n).trans (raw_iff holes w n rs loaded).symm

theorem two_sided (holes : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : load holes w = some ⟨n, rs⟩) :
    read holes w = some false ↔ ¬ HistoryCNF.BinarySAT w := by
  have eq := read_on holes w n rs loaded
  rw [read, loaded] at eq ⊢
  cases state : (reachable rs n).isEmpty <;> simp_all

theorem original (holes : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : load holes w = some ⟨n, rs⟩) :
    read holes w = some true ↔ CubeFaceZero.Robust 1 (FoldedSAT.device (RobustWitness.load w).source) :=
  (read_on holes w n rs loaded).trans (FoldedSAT.raw w).symm

theorem mesh (holes : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : load holes w = some ⟨n, rs⟩) (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0 : ℝ) 1, |g x - field rs n x| ≤ 1) :
    (∃ x ∈ Icc (0 : ℝ) 1, g x = 0) ↔ HistoryCNF.BinarySAT w :=
  (robust rs n g cont close).trans (raw_iff holes w n rs loaded).symm

end PhysicalPnp.AnchoredWord.Raw
