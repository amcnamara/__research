import PhysicalPnp.VerifierCliquePadding
import PhysicalPnp.IsingLocalProjection

/-! Every local trajectory from the supplied starting orientation to any
improving state in the padded verifier crosses a quadratic energy barrier. -/

namespace PhysicalPnp.VerifierActivationBarrier

open LocalReferenceSpin (Formula)
open VerifierCliquePadding
open IsingImprovementRadius (selectorVertex)

private theorem changed (F : Formula d) (a : IsingGaugeGrid.State F)
    (low : IsingGaugeDecision.energy F a = IsingGrid.offset F) :
    ∃ side, a (selectorVertex F side) ≠ (IsingImprovement.inactive F).val (selectorVertex F side) := by
  by_contra! same
  have yes := ((IsingGaugeDecision.at_floor F a).mp low).2
  have no := (IsingImprovement.inactive F).property.2.1
  change IsingGaugeGrid.flipBit (a (selectorVertex F true)) (a (selectorVertex F false)) = true at yes
  change IsingGaugeGrid.flipBit ((IsingImprovement.inactive F).val (selectorVertex F true))
    ((IsingImprovement.inactive F).val (selectorVertex F false)) = false at no
  rw [same true, same false, no] at yes
  contradiction

def initial (F : Formula d) (k : ℕ) := extend F k (IsingImprovement.inactive F).val

theorem initial_energy (F : Formula d) (k : ℕ) :
    logical F k (initial F k) = IsingGrid.offset F+1 := by
  rw [initial,logical_extend,IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,
    (IsingImprovement.inactive F).property.2.1,(IsingImprovement.inactive F).property.2.2]
  rfl

theorem logical_crossing (F : Formula d) (k width m : ℕ)
    (budget : width+2*m ≤ 2*k+2) {T : ℕ} (path : Fin (T+1) → Sites F k → Bool)
    (beginning : path 0 = initial F k)
    (localSteps : ∀ j : Fin T, hammingDist (path j.succ) (path j.castSucc) ≤ width)
    (better : logical F k (path (Fin.last T)) < IsingGrid.offset F+1) :
    ∃ j, IsingGrid.offset F + 2*m*(2*k+1-m) ≤ logical F k (path j) := by
  let z := path (Fin.last T)
  change logical F k z < _ at better
  rw [logical,Fintype.sum_bool] at better
  have floor := IsingGaugeDecision.floor_le F (z ∘ Sum.inl)
  have low : IsingGaugeDecision.energy F (z ∘ Sum.inl) = IsingGrid.offset F := by omega
  have aligned (side : Bool) : FerromagneticClique.walls (z ∘ group F k side) = 0 := by cases side <;> omega
  obtain ⟨side,switched⟩ := changed F (z ∘ Sum.inl) low
  let before := (IsingImprovement.inactive F).val (selectorVertex F side)
  let after := z (.inl (selectorVertex F side))
  let slice (j : Fin (T+1)) := path j ∘ group F k side
  let height (j : Fin (T+1)) := hammingDist (slice j) (fun _ => before)
  have first : slice 0 = fun _ => before := by
    change path 0 ∘ group F k side = _
    rw [beginning,initial,uniform_group]
  have last : slice (Fin.last T) = fun _ => after := by
    funext i
    exact FerromagneticClique.agrees_of_zero _ (aligned side) i 0
  have lo : height 0 = 0 := by simp [height,first]
  have hi : height (Fin.last T) = 2*k+1 := by
    change hammingDist (slice (Fin.last T)) (fun _ => before) = 2*k+1
    rw [last,FerromagneticClique.opposite_dist after before switched,Fintype.card_fin]
  let coords : Fin (2*k+1) ↪ Sites F k := ⟨group F k side,group_injective F k side⟩
  have step (i : Fin T) : height i.succ ≤ height i.castSucc + width := by
    have short : hammingDist (slice i.succ) (slice i.castSucc) ≤ width :=
      (FerromagneticClique.restrict_dist coords _ _).trans (localSteps i)
    have triangle := hammingDist_triangle (slice i.succ) (slice i.castSucc) (fun _ => before)
    change height i.succ ≤ hammingDist (slice i.succ) (slice i.castSucc) + height i.castSucc at triangle
    omega
  obtain ⟨j,atLow,atHigh⟩ := FerromagneticClique.hits_band height m (2*k+1-m) width
    (by omega) (by omega) step (by omega)
  have cost : 2*m*(2*k+1-m) ≤ FerromagneticClique.walls (slice j) := by
    have eq := FerromagneticClique.walls_exact (slice j) before
    change FerromagneticClique.walls (slice j) = 2*height j*(Fintype.card (Fin (2*k+1))-height j) at eq
    rw [eq,Fintype.card_fin,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (FerromagneticClique.band_product atLow (by omega))
  let u := path j
  have part : FerromagneticClique.walls (slice j) ≤ ∑ a : Bool, FerromagneticClique.walls (u ∘ group F k a) :=
    Finset.single_le_sum (f := fun a => FerromagneticClique.walls (u ∘ group F k a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ side)
  have copies := cost.trans part
  exact ⟨j,Nat.add_le_add (IsingGaugeDecision.floor_le F (u ∘ Sum.inl)) copies⟩

theorem crossing_batch (F : Formula d) (k width m : ℕ)
    (budget : width+2*m ≤ 2*k+2) {T : ℕ} (path : Fin (T+1) → State F k)
    (beginning : path 0 = start F k)
    (localSteps : ∀ j : Fin T, hammingDist (path j.succ) (path j.castSucc) ≤ width)
    (better : energy F k (path (Fin.last T)) < energy F k (start F k)) :
    ∃ j, base F k + 2*(IsingGrid.offset F + 2*m*(2*k+1-m)) ≤ energy F k (path j) := by
  let z j := read F k (path j)
  have init : z 0 = initial F k := by simp [z,beginning,start,read_pack,initial]
  have step (j : Fin T) : hammingDist (z j.succ) (z j.castSucc) ≤ width :=
    (FerromagneticClique.restrict_dist (labels F k).toEmbedding _ _).trans
      ((IsingLocalProjection.rounded_hamming (network F k) _ _).trans (localSteps j))
  have bound := rounded_bound F k (path (Fin.last T))
  rw [start_energy] at better
  have cheap : logical F k (z (Fin.last T)) < IsingGrid.offset F+1 := by dsimp [z]; omega
  obtain ⟨j,peak⟩ := logical_crossing F k width m budget z init step cheap
  exact ⟨j,(Nat.add_le_add_left (Nat.mul_le_mul_left 2 peak) _).trans (rounded_bound F k _)⟩

theorem crossing (F : Formula d) (k : ℕ) {T : ℕ} (path : Fin (T+1) → State F k)
    (beginning : path 0 = start F k)
    (localSteps : ∀ j : Fin T, hammingDist (path j.succ) (path j.castSucc) ≤ 1)
    (better : energy F k (path (Fin.last T)) < energy F k (start F k)) :
    ∃ j, base F k + 2*(IsingGrid.offset F + 2*k*(k+1)) ≤ energy F k (path j) := by
  have h := crossing_batch F k 1 k (by omega) path beginning localSteps better
  simpa only [show 2*k+1-k=k+1 by omega] using h

/-- Charge the peak relative to the actual starting energy. At k=2 there are
five spins per logical clique, and the excess is already at least 22 units. -/
theorem above_start (F : Formula d) (k : ℕ) {T : ℕ} (path : Fin (T+1) → State F k)
    (beginning : path 0 = start F k)
    (localSteps : ∀ j : Fin T, hammingDist (path j.succ) (path j.castSucc) ≤ 1)
    (better : energy F k (path (Fin.last T)) < energy F k (start F k)) :
    ∃ j, energy F k (start F k) + (4*k*(k+1)-2) ≤ energy F k (path j) := by
  by_cases zero : k = 0
  · exact ⟨0,by simp [zero,beginning]⟩
  · obtain ⟨j,high⟩ := crossing F k path beginning localSteps better
    refine ⟨j,?_⟩
    rw [start_energy]
    ring_nf at high ⊢
    omega

theorem one_step_control (n k : ℕ) :
    let F := FirstSymbolControl.formula true n
    (∃ s : State F k, energy F k s < energy F k (start F k)) ∧
    ∀ (T : ℕ) (path : Fin (T+1) → State F k), path 0 = start F k →
      (∀ i : Fin T, hammingDist (path i.succ) (path i.castSucc) ≤ 1) →
      energy F k (path (Fin.last T)) < energy F k (start F k) →
      ∃ j, energy F k (start F k) + (4*k*(k+1)-2) ≤ energy F k (path j) := by
  dsimp only
  refine ⟨(improvement_iff _ k).mpr ?_, fun _ path init steps yes => above_start _ k path init steps yes⟩
  let V := FirstSymbolControl.verifier
  let x := FirstSymbolControl.input true n
  let E := ParsimoniousCNF.verifierModelsEquiv V x (n+1) 1 (FirstSymbolControl.total _ _)
  exact ⟨E.symm (IsingImprovementRadius.yesCertificate n)⟩

end PhysicalPnp.VerifierActivationBarrier
