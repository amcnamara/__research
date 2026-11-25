import PhysicalPnp.WiringProbeExchangeRead
import Mathlib.Algebra.BigOperators.Fin

/-! A calibrated bank of weighted ports can recover an unknown copy
permutation when its row labels are distinct. One zero trial and one
single-wire trial per destination suffice for each channel. -/
namespace PhysicalPnp.WiringProbeExchange.Recovery

open SharingCircle (Order)
variable {R : Type*} [CommRing R]

def unitTrial (v i : Fin n) : R := if i=v then 1 else 0

private theorem column_sum (p : Order n) (w : Fin n → R) (v : Fin n) :
    (∑ i, w i * unitTrial v (p i)) = w (p.symm v) := by
  simp [unitTrial,p.apply_eq_iff_eq_symm_apply,mul_ite]

/-- Taking the difference from the zero trial exposes the total coefficient
at v. The known rail and the direct term can be subtracted in the ring. -/
theorem column (rail p : Order n) (w : Fin n → R) (v : Fin n) :
    score rail p w (fun _ => 0) - score rail p w (unitTrial v) =
      w v+w (rail.symm v)+w (p.symm v) := by
  have direct := column_sum (Equiv.refl (Fin n)) w v
  simp only [Equiv.refl_apply,Equiv.refl_symm] at direct
  simp only [score,zero_add,sub_zero,mul_one,mul_sub,mul_one,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,sub_sub_cancel,direct,column_sum]

def signature (weights : Fin k → Fin n → R) (i : Fin n) : Fin k → R := fun c => weights c i

def readings (rail : Order n) (weights : Fin k → Fin n → R) (p : Order n) :=
  fun c trial => score rail p (weights c) trial

/-- k channels are read for each of the n+1 prescribed trials. -/
def samples (rail : Order n) (weights : Fin k → Fin n → R) (p : Order n) :=
  fun c (v : Option (Fin n)) =>
    score rail p (weights c) (v.elim (fun _ => 0) unitTrial)

def readLabel (rail : Order n) (weights : Fin k → Fin n → R)
    (observed : Fin k → Option (Fin n) → R) (v : Fin n) : Fin k → R :=
  fun c => observed c none-observed c (some v)-weights c v-weights c (rail.symm v)

theorem label_correct (rail p : Order n) (weights : Fin k → Fin n → R) (v : Fin n) :
    readLabel rail weights (samples rail weights p) v=signature weights (p.symm v) := by
  funext c
  change score rail p (weights c) (fun _ => 0) - score rail p (weights c) (unitTrial v) -
    weights c v - weights c (rail.symm v)=weights c (p.symm v)
  rw [column]
  abel

theorem sample_recovers (rail : Order n) (weights : Fin k → Fin n → R)
    (distinct : Function.Injective (signature weights)) :
    Function.Injective (samples rail weights) := by
  intro p q equal
  have inverse (v : Fin n) : p.symm v=q.symm v := by
    apply distinct
    rw [←label_correct rail p,←label_correct rail q,equal]
  have inv_eq : p.symm=q.symm := Equiv.ext inverse
  simpa using congrArg (fun t : Order n => t.symm) inv_eq

/-- The necessity direction gives the instrument every trial simultaneously.
The converse uses just the finite set of samples above. -/
theorem readings_iff (rail : Order n) (weights : Fin k → Fin n → R) :
    Function.Injective (readings rail weights) ↔ Function.Injective (signature weights) := by
  constructor
  · intro reconstructs a b labels
    by_contra distinct
    have collision : readings rail weights (Equiv.swap a b) =
        readings rail weights (Equiv.refl _) := by
      funext c trial
      apply sub_eq_zero.mp
      have same := congrFun labels c
      change weights c a=weights c b at same
      simpa only [Function.id_comp,same,sub_self,zero_mul] using
        (exchange_delta (R:=R) rail id (weights c) trial distinct)
    have equal := DFunLike.congr_fun (reconstructs collision) a
    simpa [distinct] using equal.symm
  · intro labels p q all
    apply sample_recovers rail weights labels
    funext c t
    exact congrFun (congrFun all c) (t.elim (fun _ => 0) unitTrial)

/-- Assign each row the base-nine digits of its ordinal. -/
def digits (capacity : n≤9^k) (c : Fin k) (i : Fin n) : ZMod 9 :=
  finFunctionFinEquiv.symm (Fin.castLE capacity i) c

theorem digits_injective (capacity : n≤9^k) : Function.Injective (signature (digits capacity)) := by
  intro i j h
  have same : finFunctionFinEquiv.symm (Fin.castLE capacity i) =
      (finFunctionFinEquiv.symm (Fin.castLE capacity j) : Fin k → Fin 9) := h
  exact Fin.ext (congrArg (fun v : Fin (9^k) => v.val) (finFunctionFinEquiv.symm.injective same))

/-- Read the base-nine digits directly, rejecting out-of-range or corrupted
row labels that encode an ordinal beyond the public array. -/
def source (rail : Order n) (capacity : n≤9^k) (observed : Fin k → Option (Fin n) → ZMod 9)
    (v : Fin n) : Option (Fin n) :=
  let label : Fin k → Fin 9 := readLabel rail (digits capacity) observed v
  let i := (finFunctionFinEquiv label).val
  if h : i<n then some ⟨i,h⟩ else none

theorem source_correct (rail p : Order n) (capacity : n≤9^k) (v : Fin n) :
    source rail capacity (samples rail (digits capacity) p) v=some (p.symm v) := by
  have ordinal (i : Fin n) : finFunctionFinEquiv (signature (digits capacity) i : Fin k → Fin 9)=
      Fin.castLE capacity i := finFunctionFinEquiv.apply_symm_apply _
  simp only [source,label_correct,ordinal]
  exact dif_pos (p.symm v).isLt

theorem nine_capacity (rail : Order n) (k : ℕ) :
    (∃ weights : Fin k → Fin n → ZMod 9, Function.Injective (readings rail weights)) ↔ n≤9^k := by
  constructor
  · rintro ⟨weights,h⟩
    have bound := Fintype.card_le_of_injective _ ((readings_iff rail weights).mp h)
    simpa using bound
  · intro capacity
    exact ⟨digits capacity,(readings_iff rail _).mpr (digits_injective capacity)⟩

end PhysicalPnp.WiringProbeExchange.Recovery
