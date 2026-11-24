import PhysicalPnp.ClauseSyndromeReplicaDifferences
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Recover the number of successful one-board settings from positive-order
odd replica counts at the same target. The table needs one scalar reading
per replica level and integer multiplication and subtraction. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Recovery

open Differences
open ClauseWalsh (character)
open scoped BigOperators

def nodes (m : ℕ) : List ℤ := (List.range (m+1)).map ((9:ℤ)^·)

@[simp] theorem nodes_length (m : ℕ) : (nodes m).length=m+1 := by simp [nodes]

theorem nodes_positive (m : ℕ) : 0<(nodes m).prod := by
  apply List.prod_pos
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  positivity

def moment (cs : List (Cell r)) (t : Signal r) (i : ℕ) : ℤ := count (copies cs (2*i+1)) t

theorem moment_scaled (cs : List (Cell r)) (t : Signal r) (i : ℕ) :
    (2:ℤ)^r*moment cs t i=∑x : Fin r→Bool,character t x*spin cs x*((spin cs x)^2)^i := by
  unfold moment
  rw [←spectrum]
  apply Finset.sum_congr rfl
  intro x _
  rw [copies_spin,pow_add,pow_one,pow_mul]; ring

theorem annihilates (cs : List (Cell r)) (t : Signal r) (i : ℕ) :
    reduce (nodes cs.length) (moment cs t) i=0 := by
  let ns:=nodes cs.length
  have each (x : Fin r→Bool) :
      reduce ns (fun j=>character t x*spin cs x*((spin cs x)^2)^j) i=0 := by
    obtain ⟨e,cap,hit⟩:=spin_square cs x
    have has : (spin cs x)^2∈ns := List.mem_map.mpr ⟨e,List.mem_range.mpr (by omega),hit.symm⟩
    have zero : (ns.map (fun a=>a-(spin cs x)^2)).prod=0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨_,has,sub_self _⟩)
    rw [geometric,zero,zero_mul,zero_mul]
  have eq : (2:ℤ)^r*reduce ns (moment cs t) i=0 := calc
    _=reduce ns (fun j=>(2:ℤ)^r*moment cs t j) i := (scale ..).symm
    _=reduce ns (fun j=>∑x : Fin r→Bool,character t x*spin cs x*((spin cs x)^2)^j) i := by
      simp only [moment_scaled]
    _=0 := by rw [sum]; exact Finset.sum_eq_zero fun x _=>each x
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

/-- The actual integer parameters passed to the reader. -/
def levels (m : ℕ) := window (fun j : ℕ=>2*j+3) (m+1) 0

@[simp] theorem levels_length (m : ℕ) : (levels m).length=m+1 := window_length ..

def row (m : ℕ) (read : ℕ→ℤ) := (0:ℤ)::(levels m).map read

def score (m : ℕ) (read : ℕ→ℤ) := -((sweep (nodes m) (row m read)).headD 0)

private theorem tail (read : ℕ→ℤ) (n i : ℕ) :
    (window (fun j : ℕ=>2*j+3) n i).map read=
      window (fun j=>if j=0 then 0 else read (2*j+1)) n (i+1) := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    simp only [window,List.map_cons,Nat.succ_ne_zero,↓reduceIte,ih]
    rw [show 2*(i+1)+1=2*i+3 by omega]

private theorem row_window (m : ℕ) (read : ℕ→ℤ) :
    row m read=window (fun j=>if j=0 then 0 else read (2*j+1)) (1+(nodes m).length) 0 := by
  rw [nodes_length,Nat.add_comm 1]
  change (0:ℤ)::_=0::window _ (m+1) 1
  exact congrArg (List.cons 0) (tail read (m+1) 0)

theorem score_exact (cs : List (Cell r)) (t : Signal r) :
    score cs.length (fun k=>(count (copies cs k) t:ℤ))=(nodes cs.length).prod*(count cs t:ℤ) := by
  let f:=moment cs t
  have given : (fun j : ℕ=>if j=0 then (0:ℤ) else (count (copies cs (2*j+1)) t:ℤ))=
      fun j=>f j-spike (f 0) j := by
    funext j
    cases j <;> simp [f,moment,spike]
  unfold score
  rw [row_window,given,sweep_window]
  change -(reduce (nodes cs.length) (fun j=>f j-spike (f 0) j) 0)=_
  rw [difference,show reduce (nodes cs.length) f 0=0 from annihilates cs t 0,leading]
  simp [spike,f,moment,copies]

theorem score_positive (cs : List (Cell r)) (t : Signal r) :
    0<score cs.length (fun k=>(count (copies cs k) t:ℤ)) ↔ t∈outputs cs := by
  rw [score_exact,mul_pos_iff_of_pos_left (nodes_positive _),←positive]
  exact_mod_cast Iff.rfl

theorem score_divide (cs : List (Cell r)) (t : Signal r) :
    score cs.length (fun k=>(count (copies cs k) t:ℤ))/(nodes cs.length).prod=(count cs t:ℤ) := by
  rw [score_exact,mul_comm,Int.mul_ediv_cancel _ (ne_of_gt (nodes_positive _))]

theorem arithmetic_work (m : ℕ) (read : ℕ→ℤ) :
    2*updates (nodes m) (row m read)=(m+1)*(m+2) := by
  simpa only [nodes_length] using work (nodes m) (row m read) (by simp [row])

end PhysicalPnp.ClauseSyndrome.Replica.Recovery
