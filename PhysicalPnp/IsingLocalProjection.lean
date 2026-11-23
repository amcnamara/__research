import PhysicalPnp.IsingListPatch
import Mathlib.InformationTheory.Hamming

/-! Rounding a routed configuration cannot increase Hamming distance.
Each changed logical majority requires a changed site on its own physical boundary. -/

namespace PhysicalPnp.IsingLocalProjection

open IsingListPatch (Source order rounded original)
open IsingPatchLayout (Spin Side State)

def address (m : ℕ) (i : Fin n) (r : Side (order n m)) : Spin (order n m) :=
  .inl (original m i,r,0)

theorem address_injective (n m : ℕ) :
    Function.Injective (fun p : Fin n × Side (order n m) => address m p.1 p.2) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have eq : (original m i,r,(0 : Side (order n m))) = (original m j,s,0) := Sum.inl.inj h
  exact Prod.ext (Fin.ext (congrArg (fun v : IsingPatchLayout.Store (order n m) => v.1.val) eq))
    (congrArg (fun v => v.2.1) eq)

theorem boundary_congr (S : Source n m) (x y : State (order n m)) (i : Fin n)
    (same : ∀ r, x (address m i r) = y (address m i r)) : rounded S x i = rounded S y i := by
  let patch (s : State (order n m)) := fun r c => s (.inl (original m i,r,c))
  have err (b : Bool) : IsingConsensus.error (patch x) b = IsingConsensus.error (patch y) b :=
    Finset.sum_congr rfl (fun r _ => congrArg (fun v => HotChain.mismatch v b) (same r))
  change IsingSignedPatch.majority (patch x) = IsingSignedPatch.majority (patch y)
  simp only [IsingSignedPatch.majority,err]

theorem changed_site (S : Source n m) (x y : State (order n m)) {i : Fin n}
    (changed : rounded S x i ≠ rounded S y i) : ∃ r, x (address m i r) ≠ y (address m i r) := by
  by_contra! agree
  exact changed (boundary_congr S x y i agree)

/-- A disagreement in each changed source coordinate is charged to a distinct physical spin. -/
theorem rounded_hamming (S : Source n m) (x y : State (order n m)) :
    hammingDist (rounded S x) (rounded S y) ≤ hammingDist x y := by
  classical
  let row (i : Fin n) := if h : ∃ r, x (address m i r) ≠ y (address m i r) then h.choose else 0
  apply Finset.card_le_card_of_injOn (fun i => address m i (row i))
  · intro i hi
    have some := changed_site S x y (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [row,dif_pos some] using some.choose_spec⟩
  · intro i _ j _ eq
    exact congrArg Prod.fst (address_injective n m (a₁:=(i,row i)) (a₂:=(j,row j)) eq)

theorem project_step (S : Source n m) (x y : State (order n m)) (step : hammingDist x y ≤ 1) :
    hammingDist (rounded S x) (rounded S y) ≤ 1 := (rounded_hamming S x y).trans step

theorem rounded_path (S : Source n m) (z : Fin (T+1) → State (order n m)) {k : ℕ}
    (step : ∀ i : Fin T, hammingDist (z i.castSucc) (z i.succ) ≤ k) :
    ∀ i : Fin T, hammingDist (rounded S (z i.castSucc)) (rounded S (z i.succ)) ≤ k :=
  fun i => (rounded_hamming S _ _).trans (step i)

theorem path_displacement (S : Source n m) (z : Fin (T+1) → State (order n m)) {k : ℕ}
    (step : ∀ i : Fin T, hammingDist (z i.castSucc) (z i.succ) ≤ k) (j : Fin (T+1)) :
    hammingDist (rounded S (z 0)) (rounded S (z j)) ≤ j.val*k := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    calc
      _ ≤ _ + _ := hammingDist_triangle _ (rounded S (z i.castSucc)) _
      _ ≤ i.val*k+k := Nat.add_le_add ih (rounded_path S z step i)
      _ = _ := by simp [Nat.add_mul]

end PhysicalPnp.IsingLocalProjection
