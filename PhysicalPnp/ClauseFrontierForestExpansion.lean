import PhysicalPnp.ClauseFrontierForest
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators

/-! A general limit to adding higher-order overlap corrections. If every
failure pattern actually occurs, every nonempty intersection has a forced,
nonzero coefficient in any fixed signed formula valid at every point.
The same example has a short exact product calculation. -/
namespace PhysicalPnp.ClauseFrontierForest

open Std.Sat
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

def alternating (s : Finset ι) : ℤ := (if s=∅ then 1 else 0) - (-1)^s.card

theorem indicator (T : Finset ι) :
    ∑ s ∈ T.powerset, alternating s = if T=∅ then 0 else 1 := by
  simp only [alternating,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.empty_mem_powerset,
    if_true,Finset.sum_powerset_neg_one_pow_card]
  by_cases h : T=∅ <;> simp [h]

theorem exact_coefficients (weights : Finset ι → ℤ)
    (correct : ∀ T : Finset ι, (∑ s ∈ T.powerset, weights s) = if T=∅ then 0 else 1) (T : Finset ι) :
    weights T = alternating T := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  have top : T ∈ T.powerset := Finset.mem_powerset.mpr (fun _ a => a)
  have lower : (∑ s ∈ T.powerset.erase T, weights s) = ∑ s ∈ T.powerset.erase T, alternating s := by
    apply Finset.sum_congr rfl
    intro s mem
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp mem
    exact ih s (lt_of_le_of_ne (Finset.mem_powerset.mp inside) ne)
  have allSums := (correct T).trans (indicator T).symm
  rw [←Finset.sum_erase_add _ _ top,←Finset.sum_erase_add _ alternating top,lower] at allSums
  exact add_left_cancel allSums

namespace Blocks

abbrev Site (m : ℕ) := Fin m × Fin 4
def row (i : Fin m) : CNF.Clause (Site m) := List.ofFn (fun j : Fin 4 => ((i,j),true))
def formula (m : ℕ) : CNF (Site m) := (List.finRange m).map row
def profile (x : Site m → Bool) := Finset.univ.filter (fun i => (row i).eval x = false)

theorem row_iff (x : Site m → Bool) (i : Fin m) : (row i).eval x = true ↔ ∃ j, x (i,j)=true := by
  simp only [row,CNF.Clause.eval,List.any_eq_true,List.mem_ofFn]
  exact ⟨fun ⟨_,⟨j,rfl⟩,hit⟩ => ⟨j,by simpa using hit⟩,fun ⟨j,hit⟩ => ⟨_,⟨j,rfl⟩,by simpa using hit⟩⟩

theorem realized (T : Finset (Fin m)) : ∃ x : Site m → Bool, profile x = T := by
  refine ⟨fun ij => decide (ij.1 ∉ T),?_⟩
  ext i
  simp only [profile,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Bool.eq_false_iff]
  have hit := row_iff (fun ij : Site m => decide (ij.1 ∉ T)) i
  by_cases mem : i∈T <;> simpa [mem] using (not_congr hit)

/-- Pointwise correctness is necessary if the same overlap coefficients must
remain exact after every possible full pinning of the input coordinates. -/
theorem terms (w : Finset (Fin m) → ℤ)
    (valid : ∀ x : Site m → Bool, (∑ s ∈ (profile x).powerset, w s) = if profile x=∅ then 0 else 1) :
    (Finset.univ.filter (fun s : Finset (Fin m) => w s ≠ 0)).card = 2^m-1 := by
  have correct (T : Finset (Fin m)) : (∑ s ∈ T.powerset, w s) = if T=∅ then 0 else 1 := by
    obtain ⟨x,eq⟩ := realized T
    simpa only [eq] using valid x
  have same : Finset.univ.filter (fun s : Finset (Fin m) => w s ≠ 0) =
      (Finset.univ : Finset (Finset (Fin m))).erase ∅ := by
    ext s
    rw [Finset.mem_filter,Finset.mem_erase,exact_coefficients w correct s]
    by_cases h : s=∅ <;> simp [alternating,h]
  rw [same,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- Each block of four bits can be assigned in fifteen ways. The product
calculation is exact even with arbitrarily many independently failing rows. -/
theorem product_count (m : ℕ) :
    (Finset.univ.filter (fun x : Fin m → Fin 4 → Bool => (formula m).eval (fun ij => x ij.1 ij.2))).card = 15^m := by
  let options := (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ => false)
  have eq : Finset.univ.filter (fun x : Fin m → Fin 4 → Bool => (formula m).eval (fun ij => x ij.1 ij.2))
      = Fintype.piFinset (fun _ : Fin m => options) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset,options,Finset.mem_erase,
      and_true,formula,CNF.eval,List.all_map,List.all_eq_true,List.mem_finRange,true_implies,Function.comp_apply,
      row_iff,Function.ne_iff]
    simp
  rw [eq,Fintype.card_piFinset]
  have count : options.card=15 := by simp [options,Finset.card_erase_of_mem]
  simp [count]

end Blocks
end PhysicalPnp.ClauseFrontierForest
