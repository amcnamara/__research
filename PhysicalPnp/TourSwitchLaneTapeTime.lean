import PhysicalPnp.FixedSearchCrossingTraffic
import PhysicalPnp.TourSwitchLaneCrossings
import PhysicalPnp.TourSwitchLaneGap
import Mathlib.Data.Nat.Sqrt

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

/-- Every square graph is given as one uninterrupted row-major word. No
side length, private mask, permutation, or coordinate table is on the tape. -/
def DecidesSquares (M : Machine) : Prop :=
  ∀ (n : ℕ) (w : Word), w.length=n*n → ∃ t answer,
    (M.run (M.initial w []) t).control=.halt answer ∧
    (answer=true ↔ TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix n w))

theorem gap_time (M : Machine) (m : ℕ)
    (works : ∀ x y : Bits m, ∃t, (M.run (M.initial (TourSwitchLaneGap.input x y) []) t).control =
      .halt (verdict x y)) :
    ∃ x : Bits m, ∀ t, (M.run (M.initial (TourSwitchLaneGap.input x (complement x)) []) t).control =
      .halt true → 12*(m+1)^3 ≤ bits M*t := by
  obtain ⟨x,bound⟩ := hard_yes M TourSwitchLaneGap.input (TourSwitchLaneGap.cuts m)
    (TourSwitchLaneGap.separated M m) works
  refine ⟨x, fun t halt => ?_⟩
  have paid := bound t halt
  rw [TourSwitchLaneGap.cuts_card] at paid
  calc
    _ = (m+1)*(12*(m+1)^2) := by ring
    _ ≤ _ := paid

/-- At every scale a genuine Hamiltonian adjacency file forces at least
L*sqrt(L)/(144*w) head moves for this fixed machine of control width w. -/
theorem raw_time (M : Machine) (decides : DecidesSquares M) (m : ℕ) :
    ∃ w : Word, w.length=144*(m+1)^2 ∧
      TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (12*(m+1)) w) ∧
      ∃ t, (M.run (M.initial w []) t).control=.halt true ∧
        ∀ s, (M.run (M.initial w []) s).control=.halt true →
          w.length*Nat.sqrt w.length ≤ 144*bits M*s := by
  have works (x y : Bits m) : ∃ t, (M.run (M.initial (TourSwitchLaneGap.input x y) []) t).control =
      .halt (verdict x y) := by
    have square : (TourSwitchLaneGap.input x y).length=(2*TourSwitchLaneGap.lanes m)*(2*TourSwitchLaneGap.lanes m) := by
      rw [TourSwitchLaneGap.input_length,TourSwitchLaneGap.lanes_eq]
      ring
    obtain ⟨t,b,halt,spec⟩ := decides _ _ square
    have eq : b=verdict x y := Bool.eq_iff_iff.mpr
      (spec.trans ((TourSwitchLaneGap.tour_iff x y).trans decide_eq_true_iff.symm))
    exact ⟨t,eq ▸ halt⟩
  obtain ⟨x,paid⟩ := gap_time M m works
  let w := TourSwitchLaneGap.input x (complement x)
  have length : w.length=144*(m+1)^2 := TourSwitchLaneGap.input_length ..
  have good := (TourSwitchLaneGap.tour_iff x (complement x)).mpr
    (of_decide_eq_true (TourSwitchLaneCrossings.yes x))
  have side : 2*TourSwitchLaneGap.lanes m=12*(m+1) := by rw [TourSwitchLaneGap.lanes_eq]; ring
  obtain ⟨t,halt⟩ := works x (complement x)
  refine ⟨w,length,side ▸ good,t,by simpa only [TourSwitchLaneCrossings.yes] using halt,?_⟩
  intro s hs
  have sq : 144*(m+1)^2=(12*(m+1))^2 := by ring
  rw [length,sq,Nat.sqrt_eq']
  calc
    _ = 144*(12*(m+1)^3) := by ring
    _ ≤ 144*(bits M*s) := Nat.mul_le_mul_left _ (paid s hs)
    _ = _ := by ring

/-- Arbitrarily long square files defeat every proposed linear clock, even
when the machine is charged only up to its very first correct acceptance. -/
theorem past_linear (M : Machine) (decides : DecidesSquares M) (factor minimumLength : ℕ) :
    ∃ w : Word, minimumLength<w.length ∧ ∃ t, (M.run (M.initial w []) t).control=.halt true ∧
      ∀ s, (M.run (M.initial w []) s).control=.halt true → factor*w.length<s := by
  let m := 144*bits M*factor+minimumLength
  obtain ⟨w,length,_,t,halt,paid⟩ := raw_time M decides m
  have grown : minimumLength<m+1 := by dsimp [m]; omega
  have fits : m+1≤144*(m+1)^2 := by nlinarith [Nat.le_mul_self (m+1)]
  have big := grown.trans_le (fits.trans_eq length.symm)
  have side : Nat.sqrt w.length=12*(m+1) := by
    rw [length,show 144*(m+1)^2=(12*(m+1))^2 by ring,Nat.sqrt_eq']
  have more : 144*bits M*factor<Nat.sqrt w.length := by rw [side]; dsimp [m]; omega
  refine ⟨w,big,t,halt,fun s hs => ?_⟩
  by_contra! cheap
  have bound := (paid s hs).trans (Nat.mul_le_mul_left (144*bits M) cheap)
  have larger := Nat.mul_lt_mul_of_pos_left more (Nat.zero_lt_of_lt big)
  have reorder : w.length*(144*bits M*factor)=(144*bits M)*(factor*w.length) := by ring
  omega

end PhysicalPnp.TourSwitchLaneTapeTime
