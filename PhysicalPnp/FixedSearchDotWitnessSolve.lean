import PhysicalPnp.FixedSearchDotWitnessExtract
import PhysicalPnp.FixedSearchDotWitnessFiles

/-! A fixed raw-input algorithm for all the dot witnesses. It reads the
literal signs, zips the two recovered lists, and propagates the terminal
value backwards once. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open QuantumRawParity (Bits)
open ClauseOverlapLadder (total path next)

/-- The head of the returned list is the current accumulator. Its last entry is true. -/
def nodes : Word → Word → Word
  | [], _ => [true]
  | a :: as, bs =>
    let ys := nodes as bs.tail
    (ys.headD true ^^ (a && bs.headD false)) :: ys

theorem nodes_length (a b : Word) : (nodes a b).length = a.length+1 := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih => simp only [nodes, List.length_cons, ih]

private theorem tail_witness (s : Bits (n+1)) :
    Fin.tail (ParityWitness.witness s) = ParityWitness.witness (Fin.tail s) := by
  have cancel (b t : Bool) : next (!(b ^^ t)) false b = !t := by cases b <;> cases t <;> rfl
  funext j
  change path (next (!(s 0 ^^ total (Fin.tail s))) false (s 0)) (fun _ => false) (Fin.tail s) j = _
  rw [cancel]
  rfl

private theorem heads (s : Bits n) : (List.ofFn (ParityWitness.witness s)).headD true = !total s := by
  rw [List.ofFn_succ]
  exact ClauseOverlapLadder.path_first ..

theorem nodes_eq (a b : Bits n) : nodes (List.ofFn a) (List.ofFn b) = List.ofFn (ParityWitness.witness (products a b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let tail := products (Fin.tail a) (Fin.tail b)
    let s := products a b
    rw [List.ofFn_succ (f:=a), List.ofFn_succ (f:=b), List.ofFn_succ (f:=ParityWitness.witness s)]
    simp only [nodes, List.tail_cons, List.headD_cons, ih]
    change ((List.ofFn (ParityWitness.witness tail)).headD true ^^ (a 0 && b 0)) ::
        List.ofFn (ParityWitness.witness tail) =
      ParityWitness.witness s 0 :: List.ofFn (Fin.tail (ParityWitness.witness s))
    rw [heads, tail_witness, show Fin.tail s = tail from rfl]
    apply congrArg (· :: List.ofFn (ParityWitness.witness tail))
    change ((!total tail) ^^ (a 0 && b 0)) = path (!(s 0 ^^ total tail)) _ _ 0
    rw [ClauseOverlapLadder.path_first]
    change ((!total tail) ^^ (a 0 && b 0)) = !((a 0 && b 0) ^^ total tail)
    cases total tail <;> cases a 0 && b 0 <;> rfl

theorem join_word (s : Bits (n+1)) (a : Bits n) : List.ofFn (join s a) = List.ofFn s ++ List.ofFn a := by
  apply List.ext_getElem
  · simp [width]
  · intro i hi hj
    by_cases lo : i < n+1
    · rw [List.getElem_append_left (by simpa using lo)]
      simp only [List.getElem_ofFn, join, dif_pos lo]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt lo)]
      simp only [List.getElem_ofFn, List.length_ofFn, join, dif_neg lo]

/-- Return the witness in the real packed formula's numerical site order. -/
def solve (w : Word) : Word :=
  let ab := payloads w
  nodes ab.1 ab.2 ++ ab.1

theorem solve_file (a b : Bits n) : solve (file a b) = List.ofFn (witness a b) := by
  rw [solve, payloads_file]
  exact (congrArg (· ++ List.ofFn a) (nodes_eq a b)).trans (join_word _ _).symm

theorem accepted (a b : Bits n) : (formula a b).eval (assignment (solve (file a b))) = true := by
  rw [solve_file, assignment_full]
  exact (forced a b _).mpr rfl

/-- The implemented packed parser validates exactly the returned word too. -/
theorem packed_accepts (a b : Bits n) :
    ∃ p, SpectralRawFormula.parse (file a b) = some p ∧ (solve (file a b)).length = p.names.length ∧
      p.formula.eval (assignment (solve (file a b))) = true := by
  refine ⟨_, parsed a b, ?_, ?_⟩
  · simp [solve_file]
  · rw [Padded.dense, Std.Sat.CNF.eval_relabel]
    exact (forced a b _).mpr (by
      funext i
      simp only [Function.comp_apply, solve_file, assignment, Padded.coordinate, List.getElem?_ofFn,
        dif_pos i.isLt, Option.getD_some])

end PhysicalPnp.FixedSearch.DotWitness
