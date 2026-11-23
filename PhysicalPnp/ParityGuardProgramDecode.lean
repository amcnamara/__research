import PhysicalPnp.ParityGuardProgramReadout

/-! Recover the signed coefficients from a retained program image. Count
the raised bits of each of its two direction banks, then subtract. Only
the offset bank and the direction banks are read. -/

namespace PhysicalPnp.ParityGuardProgram

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseWalshTemplate (coefficient)
open ParityGuardFormula (Index directions coefficients)
open ParityGuardBinary (raise)
open ParityGuardBinaryFormula (radius)
open private below from PhysicalPnp.ParityGuardBinary

private def countLoop (f : Fin t→Bool) : List (Fin t)→Meter ℕ
  | [] => ⟨0,0⟩
  | j::js =>
    let tail := countLoop f js
    ⟨(if f j then 1 else 0)+tail.value,tail.work+1⟩

private theorem count_spec (f : Fin t→Bool) (js : List (Fin t)) :
    (countLoop f js).value=(js.map (fun j=>if f j then 1 else 0)).sum ∧
      (countLoop f js).work=js.length := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih => simp [countLoop,ih.1,ih.2]

private def countBank (f : Fin t→Bool) := countLoop f (List.finRange t)

private theorem bank_reads (f : Fin t→Bool) : (countBank f).work=t := by
  simp [countBank,count_spec]

private theorem bank_value (f : Fin t→Bool) :
    (countBank f).value=∑j,if f j then (1:ℕ) else 0 := by
  rw [countBank,(count_spec ..).1,←List.ofFn_eq_map,List.sum_ofFn]

private theorem ramp (t a : ℕ) (cap : a≤t) :
    (countBank (fun j : Fin t=>decide (j.val<a))).value=a := by
  simpa only [bank_value,decide_eq_true_eq,Finset.sum_boole] using below a t cap

def directionBank (bits : Image n m) (i : Index n) (b : Bool) :=
  countBank (fun j : Fin (radius m)=>readFast bits (.inl (.inl (i,b,j))))

def offsetBank (bits : Image n m) :=
  countBank (fun j : Fin (2*radius m)=>readFast bits (.inr j))

private theorem read_setting (F : Formula n) (m : ℕ) (s : ParityGuardBinaryFormula.Board n m) :
    readFast (image F m) s=setting (coefficient F ∅) (coefficients F) s :=
  (readFast_eq ..).trans ((read_image F m s).trans (setting_eq _ _ s).symm)

theorem direction_count (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m)
    (i : Index n) (b : Bool) : (directionBank (image F m) i b).value=raise (coefficients F i) b := by
  simp only [directionBank,read_setting,setting]
  exact ramp _ _ (ParityGuardBinary.raised_le _ _ (ParityGuardBinaryFormula.bound_slot F narrow fits i) b)

theorem offset_count (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m) :
    (offsetBank (image F m)).value=((radius m:ℤ)-coefficient F ∅).toNat := by
  simp only [offsetBank,read_setting,setting]
  obtain ⟨lo,hi⟩ := abs_le.mp (ParityGuardBinaryFormula.bound_const F narrow fits)
  exact ramp _ _ (by omega)

private def pair (bits : Image n m) (i : Index n) : Meter ℤ :=
  let a := directionBank bits i false
  let b := directionBank bits i true
  ⟨(a.value:ℤ)-b.value,a.work+b.work⟩

/-- Recover all coefficients from the bits alone. The meter counts actual
coupling-bit reads. Unused directions are included as zero entries. -/
def decode (bits : Image n m) : Meter (ℤ × Vector ℤ (directions n).length) :=
  let off := offsetBank bits
  let rows := Vector.ofFn (pair bits)
  ⟨((radius m:ℤ)-off.value,rows.map Meter.value),off.work+(rows.toList.map Meter.work).sum⟩

theorem decode_offset (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m) :
    (decode (image F m)).value.1=coefficient F ∅ := by
  change (radius m:ℤ)-((offsetBank (image F m)).value:ℤ)=_
  rw [offset_count F m narrow fits]
  obtain ⟨lo,hi⟩ := abs_le.mp (ParityGuardBinaryFormula.bound_const F narrow fits)
  omega

theorem decode_coefficient (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m)
    (i : Index n) : (decode (image F m)).value.2[i.val]=coefficients F i := by
  simp only [decode,Vector.getElem_map,Vector.getElem_ofFn,pair,direction_count F m narrow fits]
  change (raise (coefficients F i) false:ℤ)-(raise (coefficients F i) true:ℤ)=coefficients F i
  have h := ParityGuardBinary.difference (radius m) (coefficients F i)
  unfold ParityGuardBinary.group at h
  omega

theorem decode_reads (bits : Image n m) : (decode bits).work=2*radius m*((directions n).length+1) := by
  simp only [decode,offsetBank,bank_reads,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    pair,directionBank,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 2*radius m+(directions n).length*(radius m+radius m)=_
  ring

theorem decode_within_image (bits : Image n m) : (decode bits).work≤bits.toArray.size := by
  rw [decode_reads,Vector.size_toArray]
  unfold length count
  nlinarith [Nat.zero_le (radius m*(directions n).length)]

end PhysicalPnp.ParityGuardProgram
