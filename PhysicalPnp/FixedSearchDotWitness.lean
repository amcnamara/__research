import PhysicalPnp.FixedSearchParityWitness
import PhysicalPnp.FixedSearchPositiveFiles

/-! An always-satisfiable raw CNF with separated inputs. Left-hand units fix
the data bits. The right-hand clauses select which data bits to XOR into a
chain ending at true. The first logical bit is the complement of the dot product. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open private interior from PhysicalPnp.FixedSearchParityWitness

abbrev width (n : ℕ) := n+n+1

def node (i : Fin (n+1)) : Fin (width n) := ⟨i.val, by have := i.isLt; dsimp [width]; omega⟩
def data (i : Fin n) : Fin (width n) := ⟨n+1+i.val, by have := i.isLt; dsimp [width]; omega⟩

def products (a b : Bits n) : Bits n := fun i => a i && b i
def dot (a b : Bits n) := ClauseOverlapLadder.total (products a b)

def leftRows (a : Bits n) : CNF (Fin (width n)) := (List.finRange n).map fun i => [(data i,a i)]

/-- For the specified two input values, the third literal forces the next parity. -/
def row (i : Fin n) (enabled value before : Bool) : CNF.Clause (Fin (width n)) :=
  [(data i,!value), (node i.castSucc,!before), (node i.succ,before ^^ (value && enabled))]

def gate (i : Fin n) (enabled : Bool) : CNF (Fin (width n)) :=
  [row i enabled false false, row i enabled false true,
   row i enabled true false, row i enabled true true]

def rightRows (b : Bits n) : CNF (Fin (width n)) :=
  (List.finRange n).flatMap (fun i => gate i (b i)) ++ [[(node (Fin.last n),true)]] ++ Positive.pad (width n)

def formula (a b : Bits n) : CNF (Fin (width n)) := leftRows a ++ rightRows b
def file (a b : Bits n) := HistoryCNF.serialize (formula a b)
def query (a b : Bits n) := HistoryCNF.serialize (pin (formula a b) 0 false)

theorem gate_eval (i : Fin n) (e : Bool) (z : Bits (width n)) :
    (gate i e).eval z = true ↔ z (node i.succ) = (z (node i.castSucc) ^^ (z (data i) && e)) := by
  cases hx : z (data i) <;> cases hy : z (node i.castSucc) <;> cases ht : z (node i.succ) <;>
    cases e <;> simp [gate, row, CNF.eval, CNF.Clause.eval, hx, hy, ht]

private theorem gate_list (b : Bits n) (z : Bits (width n)) (is : List (Fin n)) :
    CNF.eval z (is.flatMap (fun i => gate i (b i))) = true ↔
      ∀ i ∈ is, z (node i.succ) = (z (node i.castSucc) ^^ (z (data i) && b i)) := by
  induction is with
  | nil => simp [CNF.eval]
  | cons i is ih => rw [List.flatMap_cons, CNF.eval_append, Bool.and_eq_true, gate_eval, ih, List.forall_mem_cons]

private theorem propagation (s : Bits n) (v : Bits (n+1)) :
    ((∀ i : Fin n, v i.succ = (v i.castSucc ^^ s i)) ∧ v (Fin.last n) = true) ↔
      v = ParityWitness.witness s := by
  rw [← ParityWitness.forced, ParityWitness.core, CNF.eval_append, Bool.and_eq_true, interior]
  simp [CNF.eval, CNF.Clause.eval]

theorem model (a b : Bits n) (z : Bits (width n)) : (formula a b).eval z = true ↔
    (∀ i, z (data i) = a i) ∧ (z ∘ node) = ParityWitness.witness (products a b) := by
  have left : (leftRows a).eval z = true ↔ ∀ i, z (data i) = a i := by
    simp [leftRows, CNF.eval, CNF.Clause.eval]
  have endBit : (CNF.eval z [[(node (Fin.last n),true)]]) = z (node (Fin.last n)) := by
    simp [CNF.eval, CNF.Clause.eval]
  simp only [formula, rightRows, CNF.eval_append, Bool.and_eq_true, left, Positive.pad_accepted,
    and_true, gate_list, List.mem_finRange, true_imp_iff, endBit, ← propagation, Function.comp_apply]
  constructor <;> rintro ⟨values, edges, last⟩ <;>
    exact ⟨values, fun i => by simpa only [products, values] using edges i, last⟩

def join (s : Bits (n+1)) (a : Bits n) (j : Fin (width n)) : Bool :=
  if h : j.val < n+1 then s ⟨j.val,h⟩ else a ⟨j.val-(n+1),by have := j.isLt; dsimp [width] at this; omega⟩

@[simp] theorem join_node (s : Bits (n+1)) (a : Bits n) (i : Fin (n+1)) : join s a (node i) = s i := by
  simp [join, node, i.isLt]

@[simp] theorem join_data (s : Bits (n+1)) (a : Bits n) (i : Fin n) : join s a (data i) = a i := by
  simp [join, data]

def witness (a b : Bits n) := join (ParityWitness.witness (products a b)) a

/-- All allocated Boolean sites are fixed in the unique valid assignment. -/
theorem forced (a b : Bits n) (z : Bits (width n)) : (formula a b).eval z = true ↔ z = witness a b := by
  rw [model]
  constructor
  · rintro ⟨ldata,rnode⟩
    funext j
    by_cases lo : j.val < n+1
    · let i : Fin (n+1) := ⟨j.val,lo⟩
      have h : node i = j := Fin.ext rfl
      rw [← h]
      exact (congrFun rnode i).trans (join_node _ _ _).symm
    · let i : Fin n := ⟨j.val-(n+1),by have := j.isLt; dsimp [width] at this; omega⟩
      have h : data i = j := Fin.ext (by dsimp [i,data]; omega)
      rw [← h]
      exact (ldata i).trans (join_data _ _ _).symm
  · rintro rfl
    exact ⟨fun i => join_data _ _ i, funext (fun i => join_node _ _ i)⟩

theorem witness_zero (a b : Bits n) : witness a b 0 = !dot a b := by
  change join _ a (node (0 : Fin (n+1))) = _
  rw [join_node]
  exact ClauseOverlapLadder.path_first ..

theorem satisfiable (a b : Bits n) : HistoryCNF.BinarySAT (file a b) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨_, (forced a b _).mpr rfl⟩

theorem query_decision (a b : Bits n) : HistoryCNF.binarySATLanguage (query a b) = dot a b := by
  apply Bool.eq_iff_iff.mpr
  rw [query, HistoryCNF.binarySATLanguage_correct, HistoryCNF.serialize_sat_iff]
  simp only [pin_eval, forced]
  constructor
  · rintro ⟨z, head, rfl⟩
    simpa only [witness_zero, Bool.not_eq_false'] using head
  · intro yes
    exact ⟨_, by rw [witness_zero, yes]; rfl, rfl⟩

end PhysicalPnp.FixedSearch.DotWitness
