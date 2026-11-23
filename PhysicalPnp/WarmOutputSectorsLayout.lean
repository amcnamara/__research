import PhysicalPnp.IsingPinnedClamps
import Mathlib.Logic.Equiv.Finset

/-! Addresses of the two public output ports. The reference switch at index
zero has encodable number zero and is therefore the first row of the emitted
grid for every finite CNF. -/

namespace PhysicalPnp.WarmOutputSectors

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns)
open IsingTwoTrackVerifier (order)
open IsingPinnedFeasibility (gauge selector patchId)

set_option synthInstance.maxSize 2048

private theorem cast_val {k n : ℕ} (h : k=n) (i : Fin k) :
    (Equiv.cast (congrArg Fin h) i).val=i.val := by subst n; rfl

private theorem rank_zero {A : Type*} [Fintype A] [Encodable A] (a : A) (zero : Encodable.encode a=0) :
    (Encodable.fintypeEquivFin a).val=0 := by
  letI := Encodable.decidableEqOfEncodable A
  let L := Encodable.sortedUniv A
  let Q : Fin L.length ≃ A := (Encodable.sortedUniv_nodup A).getEquivOfForallMemList _ Encodable.mem_sortedUniv
  let j := Q.symm a
  let i : Fin L.length := ⟨0,(Nat.zero_le j.val).trans_lt j.isLt⟩
  have valj : L.get j=a := Q.apply_symm_apply a
  have le : Encodable.encode (L.get i) ≤ Encodable.encode (L.get j) :=
    (Finset.univ.sort_sorted (Encodable.encode' A ⁻¹'o (· ≤ ·))).rel_get_of_le (Nat.zero_le j.val)
  have first : L.get i=a := Encodable.encode_injective (by rw [valj,zero] at le; omega)
  have eq : i=j := Q.injective (first.trans valj.symm)
  exact (cast_val (Encodable.length_sortedUniv A) j).trans (congrArg Fin.val eq.symm)

theorem refRow_zero (F : Formula d) : (PlanarVerifierReadout.refRow F).val=0 :=
  rank_zero (LocalReferenceSpin.reference F) rfl

theorem selector_address (F : Formula d) : (patchId F selector).val=0 := by
  change 0+(columns F+1)*(PlanarVerifierReadout.refRow F).val=0
  simp only [refRow_zero,Nat.mul_zero,Nat.add_zero]

theorem gauge_address (F : Formula d) : (patchId F gauge).val=IsingSyndromeVerifier.spinCount (rows F) (columns F) := by
  change IsingSyndromeVerifier.spinCount (rows F) (columns F) + (0+(columns F+1)*0) = _
  simp only [Nat.mul_zero,Nat.add_zero]

theorem shape_layout (F : Formula d) (G : Formula k) (arity : d=k)
    (shape : F.map List.length=G.map List.length) :
    order F=order G ∧ (patchId F gauge).val=(patchId G gauge).val ∧ (patchId F selector).val=(patchId G selector).val := by
  subst k
  have clauses := congrArg List.length shape
  simp only [List.length_map] at clauses
  have occ : LocalReferenceSpin.literalCount F=LocalReferenceSpin.literalCount G := congrArg List.sum shape
  have r : rows F=rows G := by simp only [rows,LocalReferenceSpin.spin_count,clauses,occ]
  have c : columns F=columns G := by simp only [columns,LocalReferenceSpin.factor_count,clauses,occ]
  simp only [order,IsingSelectorRecords.n,IsingSelectorRecords.m,IsingSelectorRecords.oldCount,
    PlanarVerifierReadout.cells,gauge_address,selector_address,r,c,and_self]

theorem records_eq (F : Formula d) : LocalCNF.records F=F.length+LocalReferenceSpin.literalCount F := by
  induction F with
  | nil => rfl
  | cons c l ih =>
    simp only [LocalCNF.records,LocalReferenceSpin.literalCount,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem binary_length_le_order (F : Formula d) : (HistoryCNF.serialize F).length ≤ order F := by
  have bits := HistoryCNF.serialize_length F
  have size : d.size≤d := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=d))
  have fac := Nat.mul_le_mul_right (LocalCNF.records F) (show 2*d.size+3≤2*d+3 by omega)
  have first : 1+(2*d.size+3)*LocalCNF.records F ≤ (2*d+3)*(LocalCNF.records F+1) := by
    rw [Nat.mul_succ]
    omega
  have row : 2*d+3≤rows F+1 := by rw [rows,LocalReferenceSpin.spin_count]; omega
  have col : LocalCNF.records F + 1 ≤ columns F+1 := by rw [columns,LocalReferenceSpin.factor_count,records_eq]; omega
  have area : (rows F+1)*(columns F+1) ≤ order F := by
    change PlanarVerifierReadout.cells F ≤ IsingSyndromeVerifier.spinCount (rows F) (columns F)+PlanarVerifierReadout.cells F+2*IsingSelectorRecords.m F
    omega
  exact bits.trans (first.trans ((Nat.mul_le_mul row col).trans area))

end PhysicalPnp.WarmOutputSectors
