import PhysicalPnp.HotChain
import Mathlib.InformationTheory.Hamming

/-! Exact cost of a partially reversed copy block and a discrete intermediate
value theorem for local update paths. Each ordered pair has a unit coupling. -/

namespace PhysicalPnp.FerromagneticClique

variable {I J : Type*} [Fintype I] [Fintype J]

def walls (s : I → Bool) := ∑ i, ∑ j, HotChain.mismatch (s i) (s j)

theorem walls_exact (s : I → Bool) (b : Bool) :
    let h := hammingDist s (fun _ => b)
    walls s = 2*h*(Fintype.card I-h) := by
  classical
  let yes := Finset.univ.filter fun i => s i = b
  let no := Finset.univ.filter fun i => s i ≠ b
  have size : yes.card+no.card = Fintype.card I := by
    simpa [yes,no] using Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I)) (fun i => s i = b)
  have term (i j : I) : HotChain.mismatch (s i) (s j) =
      (if s i = b then (if s j ≠ b then 1 else 0) else (if s j = b then 1 else 0)) := by
    cases b <;> cases hi : s i <;> cases hj : s j <;> rfl
  have inner (i : I) : (∑ j,HotChain.mismatch (s i) (s j)) = if s i = b then no.card else yes.card := by
    simp_rw [term]
    by_cases hit : s i = b
    · simp only [if_pos hit, no, Finset.card_filter]
    · simp only [if_neg hit, yes, Finset.card_filter]
  change walls s = 2*no.card*(Fintype.card I-no.card)
  rw [show Fintype.card I-no.card = yes.card by omega]
  simp only [walls, inner]
  rw [Finset.sum_ite]
  simp [yes,no]
  ring

theorem constant (b : Bool) : walls (fun _ : I => b) = 0 := by simp [walls,HotChain.mismatch]

theorem agrees_of_zero (s : I → Bool) (zero : walls s = 0) (i j : I) : s i = s j := by
  have a : HotChain.mismatch (s i) (s j) ≤ ∑ k, HotChain.mismatch (s i) (s k) :=
    Finset.single_le_sum (f := fun k => HotChain.mismatch (s i) (s k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have c : (∑ k, HotChain.mismatch (s i) (s k)) ≤ walls s :=
    Finset.single_le_sum (f := fun k => ∑ l,HotChain.mismatch (s k) (s l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have zeroCost := Nat.eq_zero_of_le_zero ((a.trans c).trans_eq zero)
  by_contra diff
  simp [HotChain.mismatch,diff] at zeroCost

theorem restrict_dist (embed : I ↪ J) (a b : J → Bool) :
    hammingDist (a ∘ embed) (b ∘ embed) ≤ hammingDist a b := by
  apply Finset.card_le_card_of_injOn embed
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · exact embed.injective.injOn

theorem opposite_dist (a b : Bool) (ne : a ≠ b) : hammingDist (fun _ : I => a) (fun _ => b) = Fintype.card I := by
  simp [hammingDist, ne]

theorem hits_level {T : ℕ} (f : Fin (T+1) → ℕ) (k : ℕ) (lo : f 0 ≤ k)
    (step : ∀ i : Fin T, f i.succ ≤ f i.castSucc+1) (hi : k ≤ f (Fin.last T)) :
    ∃ i, f i = k := by
  induction T with
  | zero => exact ⟨0,Nat.le_antisymm lo hi⟩
  | succ T ih =>
    by_cases reached : k ≤ f (Fin.last T).castSucc
    · obtain ⟨i,atLevel⟩ := ih (fun i => f i.castSucc) lo (fun i => step i.castSucc) reached
      exact ⟨i.castSucc,atLevel⟩
    · have last := step (Fin.last T)
      change f (Fin.last (T+1)) ≤ f (Fin.last T).castSucc+1 at last
      exact ⟨Fin.last _, by omega⟩

theorem hits_band {T : ℕ} (f : Fin (T+1) → ℕ) (low high width : ℕ)
    (beginning : f 0 ≤ high) (ending : low ≤ f (Fin.last T))
    (steps : ∀ i : Fin T, f i.succ ≤ f i.castSucc+width) (room : width + low ≤ high+1) :
    ∃ i, low ≤ f i ∧ f i ≤ high := by
  induction T with
  | zero => exact ⟨0,ending,beginning⟩
  | succ T ih =>
    by_cases early : low ≤ f (Fin.last T).castSucc
    · obtain ⟨i,hit⟩ := ih (fun i => f i.castSucc) beginning early (fun i => steps i.castSucc)
      exact ⟨i.castSucc,hit⟩
    · have last := steps (Fin.last T)
      change f (Fin.last (T+1)) ≤ f (Fin.last T).castSucc+width at last
      exact ⟨Fin.last _,ending,by omega⟩

theorem band_product {low h n : ℕ} (left : low ≤ h) (right : h+low ≤ n) :
    low*(n-low) ≤ h*(n-h) := by
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨γ,rfl⟩ := Nat.exists_eq_add_of_le right
  have a : low+δ+low+γ-low = δ+low+γ := by omega
  have b : low+δ+low+γ-(low+δ) = low+γ := by omega
  rw [a,b]
  nlinarith only [Nat.zero_le (δ*γ)]

end PhysicalPnp.FerromagneticClique
