import PhysicalPnp.ClauseWalshCliqueReader
import PhysicalPnp.ParityCliqueTrellis
import PhysicalPnp.IsingLocalHierarchy

/-! Every order of the actual public supports forces many entries in the
executable minimum trellis, for every choice of signs and weights. -/

namespace PhysicalPnp.ClauseWalshClique

open IsingPatchNetwork (Increasing)
open ParityBasis (compile)
open ParityTrellisSearch (report)
open private lift_order from PhysicalPnp.ClauseWalshCliqueReader
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

private theorem full_order (hn : 2≤n) (order : List (Finset (Fin n))) (same : order.Perm (rows n)) :
    ∃ es : List (Increasing (n+1)),es.map support=order ∧ ∀ e,e∈es := by
  obtain ⟨es,eq⟩ := lift_order hn order (fun _ h=>same.mem_iff.mp h)
  refine ⟨es,eq,?_⟩
  intro e
  have h := same.mem_iff.mpr ((named hn _).2 ⟨e,rfl⟩)
  rw [←eq] at h
  obtain ⟨p,hp,id⟩ := List.mem_map.mp h
  exact support_injective id ▸ hp

theorem every_trellis (hn : 2≤n) (order : List (Finset (Fin n))) (same : order.Perm (rows n)) :
    ∃ d<order.length,∀ (b : Fin order.length→Bool) (w : Fin order.length→ℕ),
      2^(n-1)≤(report (compile order).columns w ((compile order).syndrome b) d).rows.length := by
  obtain ⟨es,rfl,all⟩ := full_order hn order same
  obtain ⟨d,hd,lower⟩ := ParityCliqueTrellis.all_orders es (by omega) all
  exact ⟨d,by simpa using hd,lower⟩

theorem all_attempts (hn : 2≤n) (order : List (Finset (Fin n))) (same : order.Perm (rows n))
    (b : Fin order.length→Bool) (w : Fin order.length→ℕ) :
    2^n≤(report (compile order).columns w ((compile order).syndrome b) order.length).attempts := by
  obtain ⟨es,rfl,all⟩ := full_order hn order same
  simpa only [List.length_map] using ParityCliqueTrellis.full_attempts es (by omega) all b w

theorem code_length (hn : 1≤n) : (HistoryCNF.serialize (formula n)).length≤16*n^3 := by
  have items : LocalCNF.records (formula n)=3*(formula n).length := by
    simp [LocalCNF.records,formula,arm,List.map_map,Function.comp_def,Nat.mul_comm]
  have bin := HistoryCNF.serialize_length (formula n)
  have addr : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have pairs : (formula n).length≤n*n := by
    have card := edge_count n
    rw [Nat.mul_sub,Nat.mul_one] at card
    rw [clauses]
    omega
  have head : 2*n.size+3≤5*n := by omega
  have nonzero : 1≤n^3 := Nat.one_le_pow _ _ hn
  rw [items] at bin
  calc (HistoryCNF.serialize (formula n)).length ≤ 1+(2*n.size+3)*(3*(formula n).length) := bin
    _ ≤ 1+(5*n)*(3*(n*n)) := Nat.add_le_add_left (Nat.mul_le_mul head (Nat.mul_le_mul_left 3 pairs)) _
    _ = 1+15*n^3 := by ring
    _ ≤ 16*n^3 := by omega

/-- Even granting the named parity terms for free, all term orders of the
pruned algorithm exceed every fixed polynomial of the original bit length. -/
theorem exceeds_binary_clock (C d : ℕ) : ∃ N : ℕ,∀ n≥N,∀ order : List (Finset (Fin n)),
    order.Perm (rows n) → ∀ (b : Fin order.length→Bool) (w : Fin order.length→ℕ),
      C*(HistoryCNF.serialize (formula n)).length^d <
        (report (compile order).columns w ((compile order).syndrome b) order.length).attempts := by
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp (pow_dominates (C*16^d) (3*d))
  refine ⟨N+2,?_⟩
  intro n hn order eq b w
  calc C*(HistoryCNF.serialize (formula n)).length^d ≤ C*(16*n^3)^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (code_length (by omega)) _)
    _ = (C*16^d)*n^(3*d) := by rw [mul_pow,pow_mul,mul_assoc]
    _ < 2^n := large n (by omega)
    _ ≤ _ := all_attempts (by omega) order eq b w

end PhysicalPnp.ClauseWalshClique
