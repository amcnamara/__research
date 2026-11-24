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
theorem diagonal_injective_of_sound {L : Type*} (record : Mask n → Mask n → L)
    (read : Mask n → L → Bool)
    (rect : ∀ {x y z w}, record x y = record z w → record x w = record x y)
    (yes : ∀ x, read (complement x) (record x (complement x)) = true)
    (sound : ∀ x y, read y (record x y) = true → apart x y) :
    Function.Injective (fun x => record x (complement x)) := by
  have crossed {x z : Mask n} (eq : record x (complement x) = record z (complement z)) :
      apart x (complement z) := by
    apply sound x (complement z)
    rw [(rect eq).trans eq]
    exact yes z
  intro x z eq
  exact equal_of_crossed (crossed eq) (crossed eq.symm)

theorem diagonal_injective {L : Type*} (record : Mask n → Mask n → L)
    (read : Mask n → L → Bool)
    (rect : ∀ {x y z w}, record x y = record z w → record x w = record x y)
    (correct : ∀ x y, read y (record x y) = true ↔ apart x y) :
    Function.Injective (fun x => record x (complement x)) :=
  diagonal_injective_of_sound record read rect
    (fun x => (correct x (complement x)).2 (self_apart x)) (fun x y => (correct x y).1)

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

/-- An early-stopping protocol. The public node selects the speaker; its
bit may depend arbitrarily on that speaker's complete local input. A leaf
allows the receiver to decide privately from its own input. -/
inductive Protocol (A : Type) where
  | halt (read : A → Bool)
  | ask (fromLeft : Bool) (bit : A → Bool) (next : Bool → Protocol A)

def Protocol.answer : Protocol A → A → A → Bool
  | .halt read, _, b => read b
  | .ask fromLeft bit next, a, b => (next (bit (if fromLeft then a else b))).answer a b

def Protocol.bitsSent : Protocol A → A → A → ℕ
  | .halt _, _, _ => 0
  | .ask fromLeft bit next, a, b => (next (bit (if fromLeft then a else b))).bitsSent a b + 1

/-- Stop reading after `d` bits; pad a terminated branch with fixed zeros. -/
def Protocol.take : (d : ℕ) → Protocol A → Dialog A d
  | 0, _ => .done
  | _+1, .halt _ => FixedSearch.Crossing.Preparation.send (fun _ _ => false)
  | d+1, .ask fromLeft bit next =>
    if fromLeft then .left bit (fun t => take d (next t))
    else .right bit (fun t => take d (next t))

def Protocol.finish : (d : ℕ) → Protocol A → A → Mask d → Bool
  | _, .halt read, b, _ => read b
  | 0, .ask _ _ _, _, _ => false
  | d+1, .ask _ _ next, b, w => finish d (next (w 0)) b (Fin.tail w)

theorem Protocol.finish_iff (d : ℕ) (P : Protocol A) (a b : A) :
    finish d P b (transcript (take d P) a b) = true ↔
      P.bitsSent a b ≤ d ∧ P.answer a b = true := by
  induction d generalizing P with
  | zero => cases P <;> simp [finish, bitsSent, answer]
  | succ d ih =>
    cases P with
    | halt => simp [finish, bitsSent, answer]
    | ask fromLeft bit next =>
      cases fromLeft <;>
        simp [finish, take, transcript, bitsSent, answer, ih]

/-- A bound assumed only on the complementary positive instances already
charges one bit per three-lane block. All other runs can have arbitrary
length, since truncation accepts only on runs the original protocol accepts. -/
theorem raw_diagonal_budget (P : Protocol Word) (d : ℕ)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      P.answer (leftHalf x) (rightHalf y) = true ↔ hasTour x y)
    (budget : ∀ x : TourSwitchLaneIndex.Bits m,
      P.bitsSent (leftHalf x) (rightHalf (complement x)) ≤ d) :
    m+1 ≤ d := by
  let D := Protocol.take d P
  let record (x y : Mask (m+1)) := transcript D (leftHalf x) (rightHalf y)
  let read (y : Mask (m+1)) := Protocol.finish d P (rightHalf y)
  have answer (x y : Mask (m+1)) : read y (record x y) = true ↔
      P.bitsSent (leftHalf x) (rightHalf y) ≤ d ∧ apart x y :=
    (P.finish_iff d _ _).trans (and_congr_right fun _ =>
      (correct x y).trans (TourSwitchLaneIndex.raw_disjoint x y))
  have inj := diagonal_injective_of_sound record read (fun eq => (rectangle D eq).1)
    (fun x => (answer _ _).2 ⟨budget x, self_apart x⟩)
    (fun x y ok => ((answer x y).1 ok).2)
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Mask, FixedSearch.Crossing.Files.Payload, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Some actual Hamiltonian graph takes at least `m+1` transmitted bits,
counting only the bits sent before the protocol halts on that graph. -/
theorem raw_slow_yes (P : Protocol Word)
    (correct : ∀ x y : TourSwitchLaneIndex.Bits m,
      P.answer (leftHalf x) (rightHalf y) = true ↔ hasTour x y) :
    ∃ x : TourSwitchLaneIndex.Bits m, hasTour x (complement x) ∧
      m+1 ≤ P.bitsSent (leftHalf x) (rightHalf (complement x)) := by
  by_contra! fast
  have budget (x : TourSwitchLaneIndex.Bits m) :=
    fast x ((TourSwitchLaneIndex.raw_disjoint x _).2 (self_apart x))
  have bound := raw_diagonal_budget P m correct (fun x => Nat.le_of_lt_succ (budget x))
  omega

end PhysicalPnp.TourSwitchLaneDialogue
