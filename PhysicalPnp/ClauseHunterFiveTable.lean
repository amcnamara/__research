import PhysicalPnp.ClauseHunterControls
import PhysicalPnp.ClauseHunterScore
import PhysicalPnp.ClauseFrontierForestCycleFallback

/-! The thirty-row Hunter control has a four-cycle of positive off-diagonal
overlaps. The other twenty-six failed sets are disjoint singletons. Evaluate
Prim on the resulting integer weights after proving each entry from the five
public bits. -/
namespace PhysicalPnp.ClauseHunter.FiveTable

open Std.Sat
open ClauseFrontierAffine (constraints residual)
open ClauseFrontierFlatCount (affineCount failureCount space)
open ClauseFrontierForest (volume fails query_exact lower)
open ClauseLocalAffine (Bits)

abbrev Index := Fin five.length

private def setting (k : Fin 32) : Bits 5 := fun i => k.val.testBit i.val

private def numbering : Fin 32 ↪ Bits 5 where
  toFun := setting
  inj' := by
    have h : ∀ a b : Fin 32, setting a = setting b → a=b := by decide +kernel
    exact fun _ _ => h _ _

private theorem onto : Function.Surjective numbering := by
  have h : ∀ x : Bits 5, ∃ k : Fin 32, setting k=x := by decide +kernel
  exact h

/-- Exact failed settings, numbered in the same least-significant-bit-first
convention as the two surviving models (13 and 21). -/
private def failuresAt (i : Index) : Finset (Fin 32) :=
  match i.val with
  | 0 => {0,1}
  | 1 => {1,3}
  | 2 => {2,3}
  | 3 => {0,2}
  | k+4 => {Fin.ofNat' 32 (if k+4<13 then k+4 else if k+4<20 then k+5 else k+6)}

private theorem fail_set (i : Index) : fails (five.get i) = (failuresAt i).map numbering := by
  have table : ∀j : Index, ∀k : Fin 32, (five.get j).eval (setting k)=false ↔ k∈failuresAt j := by
    set_option maxRecDepth 10000 in decide +kernel
  ext x
  obtain ⟨k,rfl⟩ := onto x
  rw [ClauseFrontierForest.mem_fails,Finset.mem_map']
  exact table i k

def single (i : Index) : ℕ := if i.val<4 then 2 else 1
def overlap (i j : Index) : ℕ :=
  if i=j then single i else if i.val<4 ∧ j.val<4 ∧ i.val%2≠j.val%2 then 1 else 0

theorem single_at (i : Index) : failureCount [] [five.get i] = single i := by
  rw [query_exact]
  simp only [ClauseFrontierForest.actual,ClauseFrontierForest.meet,space,List.all_nil,
    Finset.filter_true_of_mem,fail_set,Finset.inter_univ,Finset.card_map]
  revert i; decide +kernel

theorem overlap_at (i j : Index) :
    failureCount [] [five.get i,five.get j] = overlap i j := by
  rw [query_exact]
  simp only [ClauseFrontierForest.actual,ClauseFrontierForest.meet,space,List.all_nil,
    Finset.filter_true_of_mem,fail_set,Finset.inter_univ,←Finset.map_inter,Finset.card_map]
  revert i j; set_option maxRecDepth 10000 in decide +kernel

theorem parts : constraints five=[] ∧ residual five=five := by
  apply ClauseFrontierForestCycle.wide_parts
  unfold ClauseFrontierForestCycle.Wide
  decide +kernel

def indexedVolume (links : List (Link Index)) : ℕ :=
  (links.map fun e=>single e.1 - e.2.elim 0 (overlap e.1)).sum

theorem indexed_volume (links : List (Link Index)) :
    volume (failureCount []) (links.map (relink five.get)) = indexedVolume links := by
  induction links with
  | nil => rfl
  | cons e ls ih =>
    rcases e with ⟨i,_|j⟩
    · change volume (failureCount []) (ls.map (relink five.get)) + (failureCount [] [five.get i] - 0) =
        (single i-0)+indexedVolume ls
      rw [ih,single_at,Nat.add_comm]
    · change volume (failureCount []) (ls.map (relink five.get)) +
        (failureCount [] [five.get i] - failureCount [] [five.get i,five.get j]) =
        (single i-overlap i j)+indexedVolume ls
      rw [ih,single_at,overlap_at,Nat.add_comm]

end PhysicalPnp.ClauseHunter.FiveTable
