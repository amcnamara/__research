import PhysicalPnp.FixedSearchCrossingProtocol
import PhysicalPnp.TourSwitchLaneIndex

/-! Worst-case two-way communication on two-layer permutation graphs.
The receiver can use its entire adjacency half and the transcript to answer.
The hypotheses impose no computational bound on either participant. -/
namespace PhysicalPnp.TourSwitchLaneDialogue

open FixedSearch.Crossing.Preparation (Dialog transcript rectangle)

abbrev Mask (n : ℕ) := Fin n → Bool

def apart (x y : Mask n) : Prop := ∀ i, x i = true → y i = false

def complement (x : Mask n) : Mask n := fun i => !x i

private theorem self_apart (x : Mask n) : apart x (complement x) := by
  intro i bit
  simp [complement, bit]

private theorem equal_of_crossed {x z : Mask n}
    (xz : apart x (complement z)) (zx : apart z (complement x)) : x = z := by
  funext i
  cases hx : x i <;> cases hz : z i
  · rfl
  · simpa [complement, hx] using zx i hz
  · simpa [complement, hz] using xz i hx
  · rfl

/-- The complementary pairs give different transcript labels. Crossing inputs
preserves the transcript, and a receiver with the same input must then give
the same answer on its diagonal and crossed pair. -/
theorem diagonal_injective {L : Type*} (record : Mask n → Mask n → L)
    (read : Mask n → L → Bool)
    (rect : ∀ {x y z w}, record x y = record z w → record x w = record x y)
    (correct : ∀ x y, read y (record x y) = true ↔ apart x y) :
    Function.Injective (fun x => record x (complement x)) := by
  have yes (x : Mask n) := (correct x (complement x)).2 (self_apart x)
  have crossed {x z : Mask n} (eq : record x (complement x) = record z (complement z)) :
      apart x (complement z) := by
    apply (correct x (complement z)).1
    rw [(rect eq).trans eq]
    exact yes z
  intro x z eq
  exact equal_of_crossed (crossed eq) (crossed eq.symm)

theorem alphabet {L : Type*} [Fintype L] (record : Mask n → Mask n → L)
    (read : Mask n → L → Bool)
    (rect : ∀ {x y z w}, record x y = record z w → record x w = record x y)
    (correct : ∀ x y, read y (record x y) = true ↔ apart x y) :
    2 ^ n ≤ Fintype.card L := by
  simpa [Mask, Fintype.card_fun] using
    Fintype.card_le_of_injective _ (diagonal_injective record read rect correct)

open TourSwitchLaneChannel (half file)
open TourSwitchLaneIndex (sender receiver)

abbrev leftHalf (x : TourSwitchLaneIndex.Bits m) := half 0 (sender x)
abbrev rightHalf (y : TourSwitchLaneIndex.Bits m) := half 1 (receiver y)

abbrev hasTour (x y : TourSwitchLaneIndex.Bits m) :=
  TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2 * (3 * (m+1)))
    (file (sender x) (receiver y)))

/-- The inputs are the actual two row-major adjacency halves. Correctness is
required only on the indicated public permutation family. -/
theorem raw_labels {L : Type*} [Fintype L] (record : Word → Word → L)
    (read : Word → L → Bool)
    (rect : ∀ {a b c d}, record a b = record c d → record a d = record a b)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      read (rightHalf y) (record (leftHalf x) (rightHalf y)) = true ↔ hasTour x y) :
    2 ^ (m+1) ≤ Fintype.card L :=
  alphabet (fun x y => record (leftHalf x) (rightHalf y))
    (fun y => read (rightHalf y)) (fun eq => rect eq)
    (fun x y => (correct x y).trans (TourSwitchLaneIndex.raw_disjoint x y))

/-- At least one bit per independent three-lane block is sent, even when
the final yes/no result stays private at the receiver. -/
theorem raw_depth (D : Dialog Word d) (read : Word → Mask d → Bool)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      read (rightHalf y) (transcript D (leftHalf x) (rightHalf y)) = true ↔ hasTour x y) :
    m+1 ≤ d := by
  have bound := raw_labels (transcript D) read (fun eq => (rectangle D eq).1) correct
  simp only [FixedSearch.Crossing.Files.Payload, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- A public schedule of `t` fixed-width packets has at most `2^(width*t)`
complete records. Sender identities or stopping times carrying additional
information must be included in those records for this bound to apply. -/
theorem raw_packets (record : Word → Word → Fin t → Mask width)
    (read : Word → (Fin t → Mask width) → Bool)
    (rect : ∀ {a b c d}, record a b = record c d → record a d = record a b)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      read (rightHalf y) (record (leftHalf x) (rightHalf y)) = true ↔ hasTour x y) :
    m+1 ≤ width*t := by
  have bound := raw_labels record read rect correct
  simp only [Mask, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ←pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end PhysicalPnp.TourSwitchLaneDialogue
