import PhysicalPnp.FixedSearchPadded
import PhysicalPnp.FixedSearchDisagreement
import PhysicalPnp.QuantumRawParityChain

/-! Removing the left endpoint pin from the parity chain gives a positive
file for every choice of edge signs. The checked search's first query puts
that pin back, with the exact original binary spelling. -/
namespace PhysicalPnp.FixedSearch.ParityWitness

open Std.Sat
open QuantumRawParity (Bits edges instantiate)
open ClauseOverlapLadder (path total next)
open SpectralRawFormula (names occurrences)
open private edge_ok from PhysicalPnp.QuantumRawParityChain
open private row from PhysicalPnp.SpectralRawFormula
open private row_coordinate from PhysicalPnp.FixedSearchPadded

def core (x : Bits n) : CNF (Fin (n+1)) :=
  instantiate x ((List.finRange n).flatMap edges) ++ [[(Fin.last n,true)]]

def file (x : Bits n) := HistoryCNF.serialize (core x)

def witness (x : Bits n) := path (!total x) (fun _ => false) x

theorem pin_chain (x : Bits n) : pin (core x) 0 false = QuantumRawParity.chain x := by
  simp [pin,core,QuantumRawParity.chain,QuantumRawParity.rows,instantiate,QuantumRawParity.Source.read]

private theorem interior (x : Bits n) (v : Bits (n+1)) (is : List (Fin n)) :
    (instantiate x (is.flatMap edges)).eval v = true ↔
      ∀i∈is,v i.succ = (v i.castSucc ^^ x i) := by
  induction is with
  | nil => simp [instantiate,CNF.eval]
  | cons i is ih =>
    change ((instantiate x (edges i)) ++ (instantiate x (is.flatMap edges))).eval v = true ↔ _
    rw [CNF.eval_append,Bool.and_eq_true,edge_ok,ih,List.forall_mem_cons]

theorem forced (x : Bits n) (v : Bits (n+1)) : (core x).eval v = true ↔ v = witness x := by
  have ends (b : Bool) : next b false (total x) = true ↔ b = !total x := by
    cases b <;> cases total x <;> decide
  have ev : (core x).eval v = true ↔
      (∀i,v i.succ = next (v i.castSucc) false (x i)) ∧ v (Fin.last n) = true := by
    rw [core,CNF.eval_append,Bool.and_eq_true,interior]
    simp [CNF.eval,CNF.Clause.eval,next]
  rw [ev]
  constructor
  · rintro ⟨step,last⟩
    have eq := ClauseOverlapLadder.path_unique (fun _ => false) x v step
    have terminal := congrFun eq (Fin.last n)
    rw [last,ClauseOverlapLadder.path_last,ClauseOverlapLadder.total_false] at terminal
    simpa only [witness,(ends _).mp terminal.symm] using eq
  · rintro rfl
    refine ⟨ClauseOverlapLadder.path_step _ _ _,?_⟩
    rw [witness,ClauseOverlapLadder.path_last,ClauseOverlapLadder.total_false]
    exact (ends _).mpr rfl

theorem satisfiable (x : Bits n) : HistoryCNF.BinarySAT (file x) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨_,(forced x _).mpr rfl⟩

theorem records (x : Bits n) : LocalCNF.records (core x) = 6*n+2 := by
  have bound := QuantumRawParity.record_count x
  rw [←pin_chain,records_pin] at bound
  omega

theorem raw_size (x : Bits n) : (file x).length ≤ 1+(2*(n+1).size+3)*(6*n+2) := by
  simpa only [file,records] using HistoryCNF.serialize_length (core x)

private def slots (i : ℕ) := [i,i+1,i,i+1]

private theorem occurrences_edges (x : Bits n) (is : List (Fin n)) :
    occurrences ((instantiate x (is.flatMap edges)).relabel Fin.val) =
      is.flatMap (fun i => slots i.val) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change i.val :: (i.val+1) :: i.val :: (i.val+1) :: _ = slots i.val ++ _
    exact congrArg (slots i.val ++ ·) ih

/-- Deduplication keeps the rightmost occurrence of each variable name.
On consecutive edges those occurrences appear in increasing order. -/
private theorem ordered (a n : ℕ) :
    ((List.range' a n).flatMap slots ++ [a+n]).dedup = List.range' a (n+1) := by
  induction n generalizing a with
  | zero => simp [List.range'_succ]
  | succ n ih =>
    let tail := (List.range' (a+1) n).flatMap slots ++ [a+1+n]
    have tailEq : tail.dedup = List.range' (a+1) (n+1) := ih (a+1)
    have absent : a ∉ tail := by
      rw [←List.mem_dedup,tailEq,List.mem_range']
      rintro ⟨i,_,h⟩
      omega
    have present : a+1 ∈ tail := by
      rw [←List.mem_dedup,tailEq,List.range'_succ]
      exact List.mem_cons_self
    rw [List.range'_succ (n:=n),List.flatMap_cons,show a+(n+1) = a+1+n by omega,
      List.range'_succ (n:=n+1)]
    change (a :: (a+1) :: a :: (a+1) :: tail).dedup = a :: _
    rw [List.dedup_cons_of_mem (by simp),List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_not_mem (by simp [absent]),List.dedup_cons_of_mem present,tailEq]

theorem names_core (x : Bits n) : names ((core x).relabel Fin.val) = List.range (n+1) := by
  have occ : occurrences ((core x).relabel Fin.val) =
      (List.finRange n).flatMap (fun i => slots i.val) ++ [n] := by
    rw [core,CNF.relabel_append]
    simp only [occurrences,List.flatMap_append] at *
    exact congrArg (· ++ [n]) (occurrences_edges x _)
  have remap := congrArg (List.flatMap slots) (List.map_coe_finRange n)
  simp only [List.flatMap_map,Function.comp_def] at remap
  rw [names,occ,remap,List.range_eq_range',List.range_eq_range']
  simpa only [Nat.zero_add] using ordered 0 n

theorem parsed (x : Bits n) : SpectralRawFormula.parse (file x) =
    some ⟨List.range (n+1),Padded.dense (core x)⟩ := by
  rw [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [names_core]
  apply congrArg (SpectralRawFormula.Packed.mk (List.range (n+1)))
  simp [Padded.dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

theorem coordinates (d : ℕ) : List.finRange (List.range d).length =
    (List.finRange d).map Padded.coordinate := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Fin.ext
    simp [Padded.coordinate]

theorem dense_pin (F : CNF (Fin d)) (i : Fin d) (b : Bool) :
    HistoryCNF.serialize (pin (Padded.dense F) (Padded.coordinate i) b) =
      HistoryCNF.serialize (pin F i b) := by
  change HistoryCNF.serialize ((pin F i b).relabel Padded.coordinate) = _
  unfold HistoryCNF.serialize
  rw [CNF.relabel_relabel]
  rfl

/-- A checked witness forces the actual first oracle reply on the file
used in the raw parity query lower bound. -/
theorem first_reply (x : Bits n) (ask : Word → Bool) (hit : (trial ask (file x)).isSome = true) :
    ask (QuantumRawParity.word x) = total x := by
  obtain ⟨v,valid,agree⟩ := (Disagreement.trial_iff ask (parsed x)).mp hit
  have unique : v ∘ Padded.coordinate = witness x :=
    (forced x _).mp (by simpa only [Padded.dense,CNF.eval_relabel] using valid)
  have first : v (Padded.coordinate 0) = !total x := by
    simpa only [Function.comp_apply,witness,ClauseOverlapLadder.path_first] using congrFun unique 0
  rw [coordinates,List.finRange_succ_eq_map,List.map_cons] at agree
  have head := agree _ (List.mem_cons_self ..)
  change ask (HistoryCNF.serialize (pin (Padded.dense (core x)) (Padded.coordinate 0) false)) =
    !v (Padded.coordinate 0) at head
  simpa only [dense_pin,pin_chain,first,Bool.not_not,QuantumRawParity.word] using head

end PhysicalPnp.FixedSearch.ParityWitness
