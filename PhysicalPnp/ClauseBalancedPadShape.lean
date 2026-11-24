import PhysicalPnp.ClauseBalancedPad

/-! Different occurrences own disjoint private names. Their original
host is the only possible intersection with another mount or old row. -/
namespace PhysicalPnp.ClauseBalancedPad

open Std.Sat (CNF)
open ClauseLinearProbe (Proper Linear OverlapOne names)
open LocalReferenceSpin (Formula)
open private map_names map_proper map_linear from PhysicalPnp.ClauseEvenPadShape

private theorem name_in (p : Vector (Fin n×Bool) m) (k : Fin m) (c) (hc : c∈mounted p k) (v : Fin (space n m))
    (hv : v∈names c) : v=base n m (p.get k).1 ∨ ∃j,v=aux n k j := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  rw [map_names] at hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  induction j using Fin.cases with
  | zero=>exact Or.inl rfl
  | succ j=>exact Or.inr ⟨j,rfl⟩

private theorem new_new (p : Vector (Fin n×Bool) m) (k l : Fin m) (ne : k≠l) (c d) (hc : c∈mounted p k)
    (hd : d∈mounted p l) : OverlapOne c d := by
  have common (v) (a : v∈names c) (b : v∈names d) : v=base n m (p.get k).1 := by
    rcases name_in p k c hc v a with eq|⟨j,rfl⟩
    · exact eq
    rcases name_in p l d hd _ b with eq|⟨t,eq⟩
    · exact (separate _ _ _ eq.symm).elim
    · exact (ne ((aux_eq ..).mp eq).1).elim
  exact fun i h₁ h₂ j h₃ h₄=>(common j h₃ h₄).trans (common i h₁ h₂).symm

private theorem old_new (p : Vector (Fin n×Bool) m) (k : Fin m) (c : CNF.Clause (Fin n)) (d) (hd : d∈mounted p k) :
    OverlapOne (c.relabel (base n m)) d := by
  have common (v) (a : v∈names (c.relabel (base n m))) (b : v∈names d) : v=base n m (p.get k).1 := by
    rcases name_in p k d hd v b with eq|⟨j,rfl⟩
    · exact eq
    rw [map_names] at a
    obtain ⟨i,_,eq⟩ := List.mem_map.mp a
    exact (separate _ _ _ eq).elim
  exact fun i h₁ h₂ j h₃ h₄=>(common j h₃ h₄).trans (common i h₁ h₂).symm

theorem proper (F : Formula n) (h : Proper F) : Proper (formula F) := by
  intro c hc
  rcases List.mem_append.mp hc with original|extra
  · exact map_proper (base ..) F h c original
  · obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp extra
    exact map_proper (mount (ports F) k) _ (ClauseEvenPad.block_proper _) c mk

theorem linear (F : Formula n) (h : Linear F) : Linear (formula F) := by
  apply List.pairwise_append.mpr
  refine ⟨map_linear (base ..) F h,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    exact ⟨fun k _=>map_linear (mount (ports F) k) _ (ClauseEvenPad.block_linear _),
      (List.nodup_finRange _).imp (fun {k l} ne c hc d hd=>new_new (ports F) k l ne c d hc hd)⟩
  · intro c hc d hd
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp hd
    exact old_new (ports F) k r d mk

end PhysicalPnp.ClauseBalancedPad
