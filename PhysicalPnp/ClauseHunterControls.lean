import PhysicalPnp.ClauseFrontierForestSearch
import PhysicalPnp.SerializedCNFSize

/-! The two finite tests of pairwise clause-failure counts. The five-bit
control numbers assignments with site zero as the least significant bit.
Both parity files use the same row ordering and the same variable names. -/
namespace PhysicalPnp.ClauseHunter

open Std.Sat

private def forbid (sites : List (Fin 5)) (a : ℕ) : CNF.Clause (Fin 5) :=
  sites.map fun i => (i,!(a.testBit i.val))

def five : CNF (Fin 5) :=
  [forbid [1,2,3,4] 0, forbid [0,2,3,4] 1, forbid [1,2,3,4] 2, forbid [0,2,3,4] 0] ++
    ((List.range 32).filter (fun j => 4≤j && j != 13 && j != 21)).map (forbid (List.finRange 5))

def fiveWord := HistoryCNF.serialize five

private def parityRow (odd a b : Bool) : CNF.Clause (Fin 6) :=
  [(0,!a),(1,!b),(2,!((a ^^ b) ^^ (!odd)))]

def matched (odd : Bool) : CNF (Fin 6) :=
  [parityRow odd false false,parityRow odd false true,parityRow odd true false,parityRow odd true true,
    [(3,false)],[(4,false)],[(5,false)],
    [(0,true),(3,true),(4,true),(5,true)],[(1,true),(3,true),(4,true),(5,true)],
    [(2,true),(3,true),(4,true),(5,true)]]

def matchedWord (odd : Bool) := HistoryCNF.serialize (matched odd)

theorem five_rows : five.length=30 := by decide +kernel
theorem matched_bits (odd : Bool) : (matchedWord odd).length=196 := by
  rw [matchedWord,SerializedCNFSize.exact_size]
  have dig : ∀ i : Fin 6, SerializedCNFSize.digits i.val = [0,1,2,2,3,3][i.val]! := by
    intro i
    have lg (x h : ℕ) (pos : 0<x) (lo : 2^h≤x) (hi : x<2^(h+1)) : x.log2=h := by
      have a := (Nat.le_log2 (by omega : x≠0)).2 lo
      have b := (Nat.log2_lt (by omega : x≠0)).2 hi
      omega
    have h1 := lg 1 0 (by decide) (by decide) (by decide)
    have h2 := lg 2 1 (by decide) (by decide) (by decide)
    have h3 := lg 3 1 (by decide) (by decide) (by decide)
    have h4 := lg 4 2 (by decide) (by decide) (by decide)
    have h5 := lg 5 2 (by decide) (by decide) (by decide)
    fin_cases i <;> first | rfl | (change (if _ then 0 else Nat.log2 _+1)=_; simp_all)
  cases odd <;> simp only [matched,parityRow,SerializedCNFSize.length,SerializedCNFSize.body,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,dig] <;> decide

theorem matched_semantics (odd : Bool) (x : Fin 6→Bool) :
    (matched odd).eval x=true ↔ odd=true ∧ x=(fun i => decide (i.val<3)) := by
  revert odd x
  decide +kernel

theorem five_semantics (x : Fin 5→Bool) :
    five.eval x=true ↔ x=(fun i => (13:ℕ).testBit i.val) ∨ x=(fun i => (21:ℕ).testBit i.val) := by
  revert x
  set_option maxRecDepth 10000 in decide +kernel

end PhysicalPnp.ClauseHunter
