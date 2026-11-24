import PhysicalPnp.TourSwitchClauseRareReadout
import PhysicalPnp.IsingLocalHierarchy

/-! A single sequence of noisy normalized power traces is consistent with
both files, at every time including adaptively chosen queries. The required
input precision for this trace-only interface eventually exceeds every
inverse polynomial in the actual binary file length. -/
namespace PhysicalPnp.TourSwitchClauseRouter.RareSector

open Std.Sat
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

noncomputable def traceSignal (n : ℕ) (sign : Bool) (t : ℕ) :=
  (rawPowerTrace (file n sign) t).re/((2:ℝ)^(n+1)*Fintype.card (labels n))

noncomputable def commonTrace (n t : ℕ) := (traceSignal n true t+traceSignal n false t)/2

theorem midpoint_error (n t : ℕ) (sign : Bool) :
    |commonTrace n t-traceSignal n sign t|≤1/(2:ℝ)^(n+2) := by
  have apart : |traceSignal n true t-traceSignal n false t|≤1/(2:ℝ)^(n+1) := by
    have sites : (0:ℝ)<Fintype.card (labels n) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (labels n))
    simpa only [traceSignal,←sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^(n+1)*Fintype.card (labels n))] using all_raw_times n t
  have bounds:=abs_le.mp apart
  unfold commonTrace
  rw [show (2:ℝ)^(n+2)=(2:ℝ)^(n+1)*2 from pow_succ ..,div_mul_eq_div_div]
  cases sign <;> exact abs_le.mpr ⟨by linarith [bounds.1,bounds.2],by linarith [bounds.1,bounds.2]⟩

theorem direct_bit (n : ℕ) (sign : Bool) :
    (file n sign)[2]?.getD false=HistoryCNF.binarySATLanguage (file n sign) := by
  obtain ⟨tail,yes,no⟩:=one_public_sign n
  rw [file_verdict]
  cases sign <;> simp [yes,no]

theorem word_bound (n : ℕ) (sign : Bool) : (file n sign).length+1≤32*(n+1)^2 := by
  have recs : LocalCNF.records (formula n sign)=3*(n+1)+2 := by
    simp [LocalCNF.records,formula,pinned,extra,negativeRow,List.map_ofFn,Function.comp_def,
      List.map_const',List.sum_replicate_nat]
    omega
  have small:=HistoryCNF.serialize_length (formula n sign)
  rw [recs] at small
  have bits : (n+1).size≤n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h := small.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 2*(n+1).size+3≤2*(n+1)+3 by omega)) 1)
  change (HistoryCNF.serialize (formula n sign)).length+1≤_
  nlinarith

theorem beyond_polynomials (C k : ℕ) : ∃N,∀n≥N,∀sign,
    C*((file n sign).length+1)^k<2^(n+2) := by
  obtain ⟨N,large⟩:=Filter.eventually_atTop.mp (pow_dominates (C*32^k) (2*k))
  refine ⟨N,?_⟩
  intro n h sign
  calc C*((file n sign).length+1)^k ≤ C*(32*(n+1)^2)^k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (word_bound n sign) _)
       _ = (C*32^k)*(n+1)^(2*k) := by rw [mul_pow,pow_mul,mul_assoc]
       _ < 2^(n+1) := large _ (by omega)
       _ ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)

/-- Even a decision rule receiving an entire real sequence can give only
one answer on the common sequence admitted by both error promises. -/
theorem indistinguishable (n : ℕ) (decideSignal : (ℕ→ℝ)→Bool) :
    ¬∀ sign (reading : ℕ→ℝ), (∀t,|reading t-traceSignal n sign t|≤1/(2:ℝ)^(n+2)) →
      decideSignal reading=HistoryCNF.binarySATLanguage (file n sign) := by
  intro correct
  have pos:=correct true (commonTrace n) (fun t=>midpoint_error n t true)
  have neg:=correct false (commonTrace n) (fun t=>midpoint_error n t false)
  rw [file_verdict] at pos neg
  simp [pos] at neg

end PhysicalPnp.TourSwitchClauseRouter.RareSector
