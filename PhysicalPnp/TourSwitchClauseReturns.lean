import PhysicalPnp.PermutationReturnCounts
import PhysicalPnp.TourSwitchClauseTraceBank

/-! The first d integer return counts determine the SAT count. The input
to the decoder is a supplied table of global traces, whose entries can
contain exponentially many returning states. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat PermutationReturnCounts

theorem full_population (F : CNF (Fin n)) :
    population (device F) (D F)=(models F).card*D F := by
  classical
  rw [population,Finset.card_filter,Fintype.sum_prod_type]
  have period (a : Fin n→Bool) (x : Site (slots F) F.length) :
      Function.minimalPeriod (device F) (a,x)=D F ↔ F.eval a=true := by
    rw [device,controlled_period]
    simpa only [site_card] using (full_period (program (slots F) F a) x).trans (full_cycle_iff F a)
  simp_rw [period]
  change (∑a : Fin n→Bool, ∑_x : Site (slots F) F.length, if F.eval a=true then 1 else 0)=_
  have single (a : Fin n→Bool) : (∑_x : Site (slots F) F.length, if F.eval a=true then 1 else 0) =
      if F.eval a=true then D F else 0 := by cases ok:F.eval a <;> simp [ok,site_card]
  simp_rw [single]
  rw [←Finset.sum_filter]
  simp [models]

private def atTime (table : Vector ℕ (d+1)) (t : ℕ) := if h:t<d+1 then table.get ⟨t,h⟩ else 0

def readReturns (d : ℕ) (table : Vector ℕ (d+1)) :=
  (bins (atTime table) d).get (Fin.last d)/d

theorem readReturns_spec (F : CNF (Fin n)) (table : Vector ℕ (D F+1))
    (observed : ∀t : Fin (D F+1), 0<t.val →
      table.get t=Matrix.trace (((device F)^t.val).permMatrix ℕ)) :
    readReturns (D F) table=(models F).card := by
  let R:=atTime table
  have actual (t : ℕ) (pos : 0<t) (up : t≤D F) : R t=returns (device F) t := by
    let j : Fin (D F+1):=⟨t,by omega⟩
    have good := (observed j pos).trans (trace_returns (device F) t)
    simpa only [R,atTime,dif_pos (Nat.lt_succ_of_le up),j] using good
  have get:=bins_spec (device F) (D F) R actual (Fin.last (D F))
  change (bins R (D F)).get (Fin.last (D F))/D F=_
  rw [get,Fin.val_last,full_population,Nat.mul_div_cancel _ (lt_of_lt_of_le (by decide : 0<2) (site_count_two F))]

theorem readPowerTraces (F : CNF (Fin n)) (table : Vector ℕ (D F+1))
    (observed : ∀t : Fin (D F+1), 0<t.val → (table.get t:ℂ)=powerTrace F t.val) :
    readReturns (D F) table=(models F).card := by
  apply readReturns_spec
  intro t pos
  have value:=observed t pos
  rw [powerTrace,matrix_trace_returns] at value
  rw [trace_returns]
  exact_mod_cast value

theorem return_bound (F : CNF (Fin n)) (t : ℕ) : returns (device F) t≤2^n*D F := by
  apply (Finset.card_le_univ _).trans_eq (register_card F)

end PhysicalPnp.TourSwitchClauseRouter
