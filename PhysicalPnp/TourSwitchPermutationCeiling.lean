import PhysicalPnp.TourSwitchCutCeiling
import PhysicalPnp.TourSwitchCutFactors
import PhysicalPnp.TourSwitchDisjointRank
import PhysicalPnp.TourSwitchLaneGap

/-! On a permutation graph, parity of the consistent root-fixed cuts
factorizes at every file position. The disjointness matrix has full rank.
Together they bound the number of independent bits any static split can
embed in this graph promise. -/
namespace PhysicalPnp.TourSwitchPermutationCeiling

open TourSwitchLaneDialogue (Mask apart)
open TourSwitchCutCeiling (Split)
open private pack ofFn_pack from PhysicalPnp.TourSwitchCutCeiling

def HasTour (v : ℕ) (w : Word) := TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix v w)

def PermutationWord (v : ℕ) (w : Word) : Prop :=
  ∃ p : Equiv.Perm (Fin v), ∀ i t, TourSwitchParse.matrix v w i t=decide (t=p i)

/-- The raw graph always has exactly one successor and predecessor per
vertex, on every mixed pair as well as every accepting pair. -/
structure Experiment (v b j : ℕ) where
  split : Split (HasTour v) b j (v^2-j)
  promised : ∀ x y, PermutationWord v (List.ofFn (split.left x) ++ List.ofFn (split.right y))

theorem width (E : Experiment (n+1) b j) : b≤n := by
  classical
  let l x := List.ofFn (E.split.left x)
  let r y := List.ofFn (E.split.right y)
  choose p board using E.promised
  have represents (x y : Mask b) : apart x y ↔ (p x y).IsCycleOn Set.univ :=
    (E.split.correct x y).symm.trans (TourSwitchCutFactors.hamiltonian_iff _ _ (board x y))
  obtain ⟨a,d,form⟩ := TourSwitchCutFactors.separable l r j p (fun _ => List.length_ofFn) board
  have dim := TourSwitchDisjointRank.factor_width a d (fun x y => by
    simpa only [represents x y] using form x y)
  have pow : 2^b≤2^n := by simpa only [TourSwitchCutParity.Color,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] using dim
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow

/-- Count a cut at most once, even when the set encoding changes at every
position. The ceiling is at most the cube of the vertex count. -/
theorem cubic (cuts : Finset (Fin ((n+1)^2+1))) (bits : Fin ((n+1)^2+1) → ℕ)
    (charts : ∀ j∈cuts, Nonempty (Experiment (n+1) (bits j) j.val)) :
    (∑j∈cuts,bits j) ≤ (n+1)^3 := by
  calc
    _ ≤ ∑ _j ∈ cuts, n := Finset.sum_le_sum (fun j hj => (charts j hj).elim width)
    _ = cuts.card*n := by simp
    _ ≤ ((n+1)^2+1)*n := Nat.mul_le_mul_right _
      (by simpa only [Fintype.card_fin] using Finset.card_le_univ cuts)
    _ ≤ _ := by nlinarith [Nat.zero_le (n^2)]

theorem file_permutation (p r : TourSwitchLaneChannel.LanePerm k) :
    PermutationWord (2*k) (TourSwitchLaneChannel.file p r) := by
  let e : (Fin 2 × Fin k) ≃ Fin (2*k) := finProdFinEquiv
  refine ⟨e.permCongr (TourSwitchLayers.lift (TourSwitchLaneChannel.layers p r)),?_⟩
  rw [←TourSwitchLaneChannel.file_spelling,TourSwitchWord.matrix_encode]
  intro i t
  rfl

private def ofWords (l r : Mask b → Word) (leftLen : ∀x, (l x).length=j)
    (rightLen : ∀y, (r y).length=v^2-j)
    (correct : ∀x y, HasTour v (l x++r y) ↔ apart x y)
    (valid : ∀x y, PermutationWord v (l x++r y)) : Experiment v b j where
  split := ⟨fun x => pack _ (leftLen x),fun y => pack _ (rightLen y),
    fun x y => by simpa only [ofFn_pack] using correct x y⟩
  promised x y := by simpa only [ofFn_pack] using valid x y

/-- Every position charged by the tape lower bound is a literal
permutation-word disjointness experiment of the stated width. -/
theorem gap_experiment (m : ℕ) (j : ℤ) (hj : j∈TourSwitchLaneGap.cuts m) :
    Nonempty (Experiment (12*(m+1)) (m+1) j.toNat) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hj
  have near : TourSwitchLaneGap.start m≤j.toNat := by omega
  have within : j.toNat≤TourSwitchLaneGap.stop m := by omega
  let l := TourSwitchLaneGap.leftPart (m:=m) j.toNat
  let r := TourSwitchLaneGap.rightPart (m:=m) j.toNat
  have eq (x y : Mask (m+1)) : l x ++ r y = TourSwitchLaneGap.input x y :=
    (TourSwitchLaneGap.input_split x y _ near).symm
  have west (x : Mask (m+1)) : (l x).length=j.toNat :=
    TourSwitchLaneGap.leftPart_length _ x within
  have side : 2*TourSwitchLaneGap.lanes m = 12*(m+1) := by rw [TourSwitchLaneGap.lanes_eq]; ring
  refine ⟨ofWords l r west ?_ ?_ ?_⟩
  · intro y
    let x : Mask (m+1) := fun _ => false
    have size := congrArg List.length (eq x y)
    rw [List.length_append,west,TourSwitchLaneGap.input_length] at size
    rw [show (12*(m+1))^2=144*(m+1)^2 by ring]
    omega
  · intro x y
    rw [eq,HasTour,←side]
    exact TourSwitchLaneGap.tour_iff x y
  · intro x y
    rw [eq,←side]
    exact file_permutation _ _

private theorem scale_cube (b : ℕ) : 144*((12*b^2)*b)=(12*b)^3 := by
  rw [mul_pow,←show 144*12=12^3 by decide,pow_succ b 2]
  ac_rfl

/-- Each of the distinct positions in gap_experiment accounts for m+1
bits. The total is exactly v³/144 for v=12(m+1) vertices. -/
theorem gap_scale (m : ℕ) :
    144*((TourSwitchLaneGap.cuts m).card*(m+1))=(12*(m+1))^3 := by
  exact (congrArg (fun k : ℕ => 144*(k*(m+1))) (TourSwitchLaneGap.cuts_card m)).trans (scale_cube _)

end PhysicalPnp.TourSwitchPermutationCeiling
