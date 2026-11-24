import PhysicalPnp.FixedSearchCrossingTraffic
import PhysicalPnp.TourSwitchLaneCrossings

/-! Count real tape transitions on complementary pairs of tour files. All
spatial cuts charge the same distribution of accepting inputs. A unit head
move can cross at most one cut. -/
namespace PhysicalPnp.TourSwitchLaneTapeTime

open FixedSearch
open FixedSearch.Crossing (bits record total_crossings)
open TourSwitchLaneIndex (Bits)
open TourSwitchLaneCrossings (complement verdict history_injective_at)

/-- Summing over cuts is valid even if the hardest input changes with the cut.
The no-advice crossing estimate applies to the entire distribution at once. -/
theorem total (M : Machine) (file : Bits m → Bits m → Word) (cuts : Finset ℤ)
    (sep : ∀ j∈cuts, DotCrossing.Separated M j file) (time : Bits m → Bits m → ℕ)
    (halts : ∀ x y, (M.run (M.initial (file x y) []) (time x y)).control=.halt (verdict x y)) :
    2^(m+1)*((m+1)*cuts.card) ≤ bits M * ∑x, time x (complement x) := by
  let log (j : ℤ) (x : Bits m) :=
    record M j (M.initial (file x (complement x)) []) (time x (complement x))
  let empty (_ : Bits m) : Crossing.Files.Payload 0 := Fin.elim0
  have pos : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have room : Fintype.card (Option (Option (Control M.extraStates)))≤2^(bits M) := by
    rw [Fintype.card_option]
    exact Nat.lt_size_self (Crossing.alphabet M)
  have each (j : ℤ) (hj : j∈cuts) : 2^(m+1)*(m+1) ≤ bits M * ∑x, (log j x).length := by
    have unique := history_injective_at M j file (sep j hj) time halts
    have inj : Function.Injective (fun x => (empty x, log j x)) :=
      fun _ _ eq => unique (congrArg Prod.snd eq)
    simpa only [Nat.mul_zero,Nat.zero_add] using
      Crossing.Traffic.expected_bits (bits M) pos room (log j) empty inj
  calc
    _ = ∑_j ∈ cuts, 2^(m+1)*(m+1) := by simp; ring
    _ ≤ ∑j ∈ cuts, bits M * ∑x, (log j x).length := Finset.sum_le_sum each
    _ = bits M * ∑x, ∑j ∈ cuts, (log j x).length := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun x _ =>
      total_crossings M cuts (M.initial (file x (complement x)) []) (time x (complement x))))

/-- Some accepting file pays for every independent bit at every cut. Its
first halting time already satisfies the inequality. -/
theorem hard_yes (M : Machine) (file : Bits m → Bits m → Word) (cuts : Finset ℤ)
    (sep : ∀ j∈cuts, DotCrossing.Separated M j file)
    (works : ∀ x y, ∃t, (M.run (M.initial (file x y) []) t).control=.halt (verdict x y)) :
    ∃ x, ∀ t, (M.run (M.initial (file x (complement x)) []) t).control=.halt true →
      (m+1)*cuts.card ≤ bits M * t := by
  classical
  let time (x y : Bits m) := Nat.find (works x y)
  let finish (x : Bits m) := time x (complement x)
  have paid := total M file cuts sep time (fun x y => Nat.find_spec (works x y))
  obtain ⟨x,_,maximal⟩ := Finset.exists_max_image Finset.univ finish Finset.univ_nonempty
  have top : (∑z,finish z) ≤ 2^(m+1)*finish x := calc
    _ ≤ ∑_z : Bits m,finish x := Finset.sum_le_sum (fun z hz => maximal z hz)
    _ = _ := by simp [Bits,TourSwitchLaneIndex.Block,Fintype.card_fun]
  refine ⟨x, fun t halt => ?_⟩
  have earliest : finish x ≤ t := Nat.find_min' (works x (complement x))
    (by simpa only [TourSwitchLaneCrossings.yes] using halt)
  apply Nat.le_of_mul_le_mul_left (c:=2^(m+1)) _ (Nat.pow_pos (by decide : 0<2))
  calc
    _ ≤ _ := paid
    _ ≤ bits M * (2^(m+1)*t) := Nat.mul_le_mul_left _
      (top.trans (Nat.mul_le_mul_left _ earliest))
    _ = _ := by ring

end PhysicalPnp.TourSwitchLaneTapeTime
