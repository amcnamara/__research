import PhysicalPnp.PinBatchSearch
import PhysicalPnp.PinningOrder

/-!
A single fixed bank of ordinary coordinate clamps must include every full
assignment to reconstruct all members of an unknown family of at most `d+1`
binary words. The two possible inputs at each center differ by that center
alone. The output requirement is exact recovery of the entire family.
-/

namespace PhysicalPnp.PinLocality

open Transmission (Word)
open PinBatchSearch (answers mem_answers)
abbrev toggle (i : Fin d) (x : Word d) := PinningOrder.flip i x

def neighbors (x : Word d) : Finset (Word d) := Finset.univ.image (toggle · x)

def ball (x : Word d) := insert x (neighbors x)

theorem mem_neighbors (x y : Word d) : y ∈ neighbors x ↔ ∃ i, toggle i x = y := by
  simp [neighbors]

theorem flip_ne (x : Word d) (i : Fin d) : toggle i x ≠ x := by
  intro h
  have eq := congrFun h i
  simp [toggle] at eq

theorem center_absent (x : Word d) : x ∉ neighbors x := by
  rintro h
  obtain ⟨i,hi⟩ := (mem_neighbors x x).mp h
  exact flip_ne x i hi

theorem neighbors_card (x : Word d) : (neighbors x).card = d := by
  have inj : Function.Injective (fun i => toggle i x) := by
    intro i j eq
    by_contra diff
    have h := congrFun eq i
    simp [toggle, PinningOrder.flip, Function.update_of_ne diff] at h
  simp [neighbors, Finset.card_image_of_injective _ inj]

theorem ball_card (x : Word d) : (ball x).card = d+1 := by
  simp [ball, center_absent, neighbors_card]

/-- A coordinate clamp permits each free bit to be substituted independently.
Contradictory pin lists give the empty mask, which also satisfies this condition. -/
def Cubical (q : Finset (Word d)) :=
  ∀ x ∈ q, ∀ y ∈ q, ∀ i, Function.update x i (y i) ∈ q

abbrev Clamp (d : ℕ) := Fin d → Option Bool

def mask (p : Clamp d) : Finset (Word d) :=
  Finset.univ.filter fun x => ∀ i b, p i = some b → x i = b

theorem mem_mask (p : Clamp d) (x : Word d) :
    x ∈ mask p ↔ ∀ i b, p i = some b → x i = b := by simp [mask]

theorem cubical_mask (p : Clamp d) : Cubical (mask p) := by
  intro x hx y hy i
  apply (mem_mask p _).mpr
  intro j b hj
  by_cases eq : j = i
  · subst j
    simpa using (mem_mask p y).mp hy i b hj
  · simpa [Function.update_of_ne eq] using (mem_mask p x).mp hx j b hj

theorem cubical_list (ps : PinningOrder.Pins (Fin d)) :
    Cubical (PinningOrder.select Finset.univ ps) := by
  intro x hx y hy i
  simp only [PinningOrder.select, Finset.mem_filter, Finset.mem_univ, true_and,
    PinningOrder.accepts, List.all_eq_true, beq_iff_eq] at hx hy ⊢
  intro p hp
  by_cases eq : p.1 = i
  · subst i
    simpa using hy p hp
  · simpa [Function.update_of_ne eq] using hx p hp

theorem full_mask (x : Word d) : mask (fun i => some (x i)) = {x} := by
  ext y
  rw [mem_mask, Finset.mem_singleton]
  constructor
  · exact fun h => funext (fun i => h i _ rfl)
  · rintro rfl i b h
    exact Option.some.inj h

private theorem hit_ball (x : Word d) (q : Finset (Word d)) :
    (ball x ∩ q).Nonempty ↔ x ∈ q ∨ (neighbors x ∩ q).Nonempty := by
  simp only [Finset.Nonempty, Finset.mem_inter, ball, Finset.mem_insert]
  aesop

/-- The singleton at the center is the only subcube whose response changes. -/
theorem separates (x : Word d) (q : Finset (Word d)) (cube : Cubical q) :
    (¬ (neighbors x ∩ q).Nonempty ∧ (ball x ∩ q).Nonempty) ↔ q = {x} := by
  constructor
  · rintro ⟨miss,hit⟩
    have hx := ((hit_ball x q).mp hit).resolve_right miss
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hx, ?_⟩
    intro y hy
    by_contra ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have flipIn := cube x hx y hy i
    rw [Bool.eq_not_of_ne hi] at flipIn
    exact miss ⟨toggle i x, Finset.mem_inter.mpr ⟨(mem_neighbors x _).mpr ⟨i,rfl⟩,flipIn⟩⟩
  · rintro rfl
    simp [ball, center_absent]

/-- Each successful decoder must dedicate a full query even if it need only
distinguish the two promised inputs at this single center. -/
theorem mandatory (Q : Fin k → Finset (Word d)) (cube : ∀ i, Cubical (Q i))
    (x : Word d) (different : answers Q (neighbors x) ≠ answers Q (ball x)) :
    ∃ i, Q i = {x} := by
  by_contra! none
  apply different
  ext i
  rw [mem_answers, mem_answers]
  constructor
  · exact fun hit => (hit_ball x _).mpr (.inr hit)
  · intro hit
    by_contra miss
    exact none i ((separates x _ (cube i)).mp ⟨miss,hit⟩)

theorem pair_lower (Q : Fin k → Finset (Word d)) (cube : ∀ i, Cubical (Q i))
    (different : ∀ x, answers Q (neighbors x) ≠ answers Q (ball x)) : 2^d ≤ k := by
  classical
  choose j hj using fun x => mandatory Q cube x (different x)
  have inj : Function.Injective j := by
    intro u v h
    have eq : ({u} : Finset (Word d)) = {v} := (hj u).symm.trans ((congrArg Q h).trans (hj v))
    simpa using eq
  simpa [Word] using Fintype.card_le_of_injective j inj

private theorem answers_ne (Q : Fin k → Finset (Word d)) (x : Word d)
    (read : Finset (Fin k) → Finset (Word d))
    (left : read (answers Q (neighbors x)) = neighbors x)
    (right : read (answers Q (ball x)) = ball x) : answers Q (neighbors x) ≠ answers Q (ball x) := by
  intro equal
  have same := left.symm.trans ((congrArg read equal).trans right)
  exact center_absent x (same.symm ▸ Finset.mem_insert_self x (neighbors x))

theorem sparse_lower (Q : Fin k → Finset (Word d)) (cube : ∀ i, Cubical (Q i))
    (read : Finset (Fin k) → Finset (Word d))
    (correct : ∀ w, w.card ≤ d+1 → read (answers Q w) = w) : 2^d ≤ k := by
  exact pair_lower Q cube fun x => answers_ne Q x read
    (correct _ (by simp [neighbors_card])) (correct _ (ball_card x).le)

/-- With at least one coordinate, both adversarial inputs are nonempty. -/
theorem nonempty_lower (positive : 0 < d) (Q : Fin k → Finset (Word d))
    (cube : ∀ i, Cubical (Q i)) (read : Finset (Fin k) → Finset (Word d))
    (correct : ∀ w, w.Nonempty → w.card ≤ d+1 → read (answers Q w) = w) : 2^d ≤ k := by
  apply pair_lower Q cube
  intro x
  exact answers_ne Q x read (correct _ (Finset.card_pos.mp (by simpa [neighbors_card] using positive))
    (by simp [neighbors_card])) (correct _ (Finset.insert_nonempty _ _) (ball_card x).le)

def singles (d : ℕ) (i : Fin (2^d)) : Clamp d := fun j => some ((Transmission.wordIndex d).symm i j)

def decode (d : ℕ) (a : Finset (Fin (2^d))) := a.image (Transmission.wordIndex d).symm

/-- The matching batch of full pins recovers every family, including the empty one. -/
theorem singles_correct (w : Finset (Word d)) :
    decode d (answers (fun i => mask (singles d i)) w) = w := by
  have single (i : Fin (2^d)) : mask (singles d i) = {(Transmission.wordIndex d).symm i} :=
    full_mask _
  ext x
  simp only [decode, Finset.mem_image, mem_answers, single]
  constructor
  · rintro ⟨i,⟨y,hy⟩,rfl⟩
    obtain ⟨hyw,eq⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_singleton.mp eq ▸ hyw
  · intro hx
    exact ⟨Transmission.wordIndex d x, ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩,by simp⟩

end PhysicalPnp.PinLocality
