import PhysicalPnp.ClauseCubicGaugeMeasurements
import Mathlib.Data.Nat.Choose.Bounds

/-! Indexed reads of the already acquired bank for the sign-frame test.
For each unordered coordinate pair the algorithm reads one quadratic
coefficient and one cubic coefficient for every possible third site. -/

namespace PhysicalPnp.ClauseCubicGauge

open GroundReadoutBinary (Clause)
open ClauseThermalPinReconstruction (lookups)
open ClauseThermalPinReconstruction.ArrayDecoder (Bank indexed indexed_eq)
open private left_sum right_sum from PhysicalPnp.ClauseThermalPinReconstructionCost

def pairReport (buf : Bank n) (i j : Fin n) : List (Clause n) × ℕ :=
  if i<j then
    let p := indexed buf 3 ({i,j} : Support n)
    let rr := ∑ k ∈ other i j, let v := indexed buf 3 (insert k {i,j}); (|v.1|,v.2)
    (pairClauses i j p.1 rr.1,p.2+rr.2)
  else ([],0)

theorem pairReport_eq (buf : Bank n) (i j : Fin n) :
    pairReport buf i j =
      if i<j then (pairClauses i j (measuredCoefficient buf {i,j})
        (∑ k ∈ other i j,|measuredCoefficient buf (insert k {i,j})|),6+26*(other i j).card)
      else ([],0) := by
  by_cases order : i<j
  · simp only [pairReport,if_pos order]
    have pc : ({i,j} : Support n).card = 2 := by simp [order.ne]
    have thr (k : Fin n) (hk : k∈other i j) : (insert k ({i,j} : Support n)).card=3 := by
      obtain ⟨ki,kj⟩ := (mem_other i j k).mp hk
      simp [ki,kj,order.ne]
    have pSize := (pair_small i j).trans (by decide : 2≤3)
    rw [indexed_eq buf 3 _ pSize pSize,pc]
    have rep : (∑ k ∈ other i j,
        let v := indexed buf 3 (insert k {i,j}); (|v.1|,v.2))=
        ∑k∈other i j,(|measuredCoefficient buf (insert k {i,j})|,26) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [indexed_eq buf 3 _ (triple_small i j k) (triple_small i j k),thr k hk]
      rfl
    rw [rep,left_sum,right_sum]
    simp [lookups,measuredCoefficient,Nat.mul_comm]
  · simp [pairReport,order]

private def pairReports (buf : Bank n) :=
  (List.finRange n).flatMap (fun i=>(List.finRange n).map (pairReport buf i))

def compileReport (buf : Bank n) : List (Clause n) × ℕ :=
  let rows := pairReports buf
  (rows.flatMap Prod.fst,(rows.map Prod.snd).sum)

theorem compileReport_value (buf : Bank n) :
    (compileReport buf).1=constraintsFrom (measuredCoefficient buf) := by
  have first (i j : Fin n) : (pairReport buf i j).1=
      if i<j then pairClauses i j (measuredCoefficient buf {i,j})
        (∑ k∈other i j,|measuredCoefficient buf (insert k {i,j})|) else [] := by
    rw [pairReport_eq]
    split <;> rfl
  simp [compileReport,pairReports,List.flatMap_assoc,List.flatMap_map,Function.comp_def,first,constraintsFrom]

private theorem triangular (n c : ℕ) :
    (∑ i : Fin n,∑ j : Fin n,if i<j then c else 0)=n.choose 2*c := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Fin.sum_univ_castSucc]
    have row (i : Fin n) : (∑j : Fin (n+1),if i.castSucc<j then c else 0)=
        (∑j : Fin n,if i<j then c else 0)+c := by rw [Fin.sum_univ_castSucc]; simp
    simp_rw [row]
    have last : (∑j : Fin (n+1),if Fin.last n<j then c else 0) = 0 :=
      Finset.sum_eq_zero fun j _=>if_neg (not_lt.mpr (Fin.le_last j))
    rw [last,Finset.sum_add_distrib,ih,Nat.choose_succ_succ n 1,Nat.add_mul]
    simp [Nat.add_comm]

private theorem flatten_sum (L : List α) (f : α→List β) (cost : β→ℕ) :
    ((L.flatMap f).map cost).sum=(L.map (fun i=>((f i).map cost).sum)).sum := by
  induction L with
  | nil=>rfl
  | cons i L ih=>simp [ih]

theorem compileReport_exact (buf : Bank n) :
    (compileReport buf).2=n.choose 2*(6+26*(n-2)) := by
  have rest (i j : Fin n) (ne : i≠j) : (other i j).card=n-2 := by
    have eq : other i j=({i,j} : Support n)ᶜ := by ext k; simp
    rw [eq,Finset.card_compl,Fintype.card_fin]
    simp [ne]
  have pairs (i j : Fin n) : (pairReport buf i j).2=if i<j then 6+26*(n-2) else 0 := by
    rw [pairReport_eq]
    split
    · rename_i h; simp [rest i j h.ne]
    · rfl
  simp only [compileReport,pairReports,flatten_sum,List.map_map,Function.comp_def,pairs]
  simp_rw [←List.ofFn_eq_map,List.sum_ofFn]
  exact triangular _ _

theorem compileReport_reads (buf : Bank n) : (compileReport buf).2≤n*n*(6+26*n) := by
  rw [compileReport_exact,←sq]
  exact Nat.mul_le_mul (Nat.choose_le_pow n 2)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 26 (Nat.sub_le n 2)) 6)

theorem hundred_reads (buf : Bank 100) : (compileReport buf).2=12642300 :=
  (compileReport_exact buf).trans (by decide)

end PhysicalPnp.ClauseCubicGauge
