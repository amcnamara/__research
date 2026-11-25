import PhysicalPnp.SharingCircleSeam
import PhysicalPnp.SerializedCNFSize
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! Reassigning copy ports permutes the actual address contributions in the
serialized binary word, preserving even the total number of numeral bits. -/

namespace PhysicalPnp.SharingCircle

open Std.Sat

private def fee (u : Site n) := 3+2*SerializedCNFSize.digits (finProdFinEquiv u).val
private def bytes (F : CNF (Site n)) :=
  ((F.relabel finProdFinEquiv).map (fun c=>2+SerializedCNFSize.body c)).sum

private theorem bytes_append (F G : CNF (Site n)) : bytes (F++G)=bytes F+bytes G := by
  simp [bytes,CNF.relabel]

private theorem bytes_three (t : Triple (Site n)) : bytes t.rows=8+3*(fee t.a+fee t.b+fee t.c) := by
  simp [Triple.rows,bytes,fee,CNF.relabel,CNF.Clause.relabel,SerializedCNFSize.body]
  ring

private def fixedFee (e : Order n) (j : Fin n) :=
  24+3*(fee (data j)+fee (data (e j))+fee (data j)+fee (copy j)+2*fee (left j)+2*fee (right j))

private theorem block_bytes (e σ : Order n) (j : Fin n) :
    bytes (block e σ j)=fixedFee e j+3*fee (copy (σ j)) := by
  rw [block,bytes_append,bytes_append,bytes_three,bytes_three,bytes_three]
  simp only [triple,fixedFee]
  ring

private theorem file_bytes (e σ : Order n) :
    (word e σ).length=1+(∑i,fixedFee e i)+(∑i : Fin n,3*fee (copy i)) := by
  have parts (ids : List (Fin n)) :
      bytes (ids.flatMap (block e σ))=((ids.map fun j=>fixedFee e j+3*fee (copy (σ j))).sum) := by
    induction ids with
    | nil=>rfl
    | cons j js ih=>rw [List.flatMap_cons,bytes_append,block_bytes,ih,List.map_cons,List.sum_cons]
  rw [word,SerializedCNFSize.exact_size]
  change 1+bytes ((List.finRange n).flatMap (block e σ))=_
  rw [parts,←List.ofFn_eq_map,List.sum_ofFn,Finset.sum_add_distrib,Equiv.sum_comp σ (fun i=>3*fee (copy i))]
  omega

theorem same_length (e σ τ : Order n) : (word e σ).length=(word e τ).length := by rw [file_bytes,file_bytes]
theorem matched_length (r : ℕ) : (matched r true).length=(matched r false).length := same_length _ _ _

theorem records (e σ : Order n) : LocalCNF.records (coded e σ)=39*n := by
  have measure (ids : List (Fin n)) :
      LocalCNF.records (CNF.relabel finProdFinEquiv (ids.flatMap (block e σ)))=39*ids.length := by
    induction ids with
    | nil=>rfl
    | cons i ids ih=>
      have plus (F G : CNF (Site n)) : LocalCNF.records ((F++G).relabel finProdFinEquiv)=
          LocalCNF.records (F.relabel finProdFinEquiv)+LocalCNF.records (G.relabel finProdFinEquiv) := by
        simp [CNF.relabel,LocalCNF.records]
      rw [List.flatMap_cons,plus,show LocalCNF.records ((block e σ i).relabel finProdFinEquiv)=39 from rfl,ih,List.length_cons]
      omega
  simpa [coded,formula] using measure (List.finRange n)

theorem size (e σ : Order n) : (word e σ).length≤1+(2*(n*4).size+3)*(39*n) := by
  simpa [records] using HistoryCNF.serialize_length (coded e σ)

theorem polynomial_size (e σ : Order n) : (word e σ).length≤1+(8*n+3)*(39*n) := by
  apply (size e σ).trans
  have bound : (n*4).size≤n*4:=Nat.size_le.mpr Nat.lt_two_pow_self
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 2*(n*4).size+3≤8*n+3 by omega)) 1

end PhysicalPnp.SharingCircle
