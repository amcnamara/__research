import PhysicalPnp.TourSwitchPairedPruned
import PhysicalPnp.TourSwitchRawBranchWork

/-! A standalone reader for the canonical row-major paired-switch board
after arbitrary edge deletions. The square size is inferred from the file.
An out-of-template file and a proved absence of a tour have distinct tags.
The input list is copied once into an array for all adjacency lookups. -/
namespace PhysicalPnp.TourSwitchPairedPruned

open TourSwitchPaired (Size Vertex number successor marks)
open TourSwitchParse (Matrix Cover)
open TourSwitchRawBranch (Hamiltonian destinations)

def guardBoard (e : Fin n ≃ Vertex m) (A : Matrix n) : Bool :=
  let numbers := List.finRange n
  numbers.all fun i =>
    let u := e i
    let off := target e u false
    let on_ := target e u true
    numbers.all fun j => !(A i j) || (j == off || j == on_)

theorem guard_iff (e : Fin n ≃ Vertex m) (A : Matrix n) :
    guardBoard e A = true ↔ Contained e A := by
  have allowed (i j : Fin n) :
      (j = target e (e i) false ∨ j = target e (e i) true) ↔
        TourSwitchPaired.matrix e i j = true := by
    simp [TourSwitchPaired.matrix, TourSwitchPaired.graph, target, Equiv.eq_symm_apply]
  simp only [guardBoard, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, allowed, Contained]
  constructor
  · intro h i j hit
    exact (h i j).resolve_left (by simp [hit])
  · intro h i j
    cases agree : A i j with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i j agree)

inductive Result where
  | outside
  | noTour
  | tour (settings : List (Option Bool)) (next : List ℕ)
  deriving DecidableEq, Repr

structure Ledger where
  value : Result
  rawReads : ℕ
  work : ℕ

private def output : Option (Witness n m) → Result
  | none => .noTour
  | some w => .tour w.settings.toList (destinations w.next)

/-- The guard considers at most n² entries after precomputing two possible
destinations per source. The search considers three settings with six
adjacency reads per block. The other allowances cover numbered addresses,
all list/array operations, and both output lists. One indexed arithmetic
operation includes division and remainder on vertex indices. -/
def inspect (e : Fin n ≃ Vertex m) (A : Matrix n) : Ledger :=
  let guardWork := 16*(n*n) + 240*n + 10
  if guardBoard e A then
    ⟨output (select e A), n*n + 18*(m+1), guardWork + 1800*(m+1) + 120*n + 12⟩
  else ⟨.outside, n*n, guardWork⟩

theorem inspect_value (e : Fin n ≃ Vertex m) (A : Matrix n) :
    (inspect e A).value = if guardBoard e A then output (select e A) else .outside := by
  unfold inspect
  split <;> rfl

def parameter (length : ℕ) : ℕ := TourSwitchWord.side length / 6 - 1

theorem parameter_at (m : ℕ) : parameter (Size m * Size m) = m := by
  rw [parameter, TourSwitchWord.side_square]
  unfold Size
  omega

def DomainAt (m : ℕ) (raw : Word) : Prop :=
  raw.length = Size m * Size m ∧
    Contained (number m).symm (TourSwitchParse.matrix (Size m) raw)

def Domain (raw : Word) : Prop := ∃ m, DomainAt m raw

def report (raw : Word) : Ledger :=
  let len := raw.length
  let m := parameter len
  let n := Size m
  let setup := TourSwitchRawBranch.sideAllowance len + 8
  if n*n = len then
    let data := raw.toArray
    let tail := inspect (number m).symm (TourSwitchParse.bytes n data)
    ⟨tail.value, len + tail.rawReads, setup + 3*len + 2 + tail.work⟩
  else ⟨.outside, 0, setup⟩

def read (raw : Word) := (report raw).value

theorem read_at (raw : Word) (m : ℕ) (length : raw.length = Size m * Size m) :
    read raw = (inspect (number m).symm (TourSwitchParse.matrix (Size m) raw)).value := by
  have idx : parameter raw.length = m := length ▸ parameter_at m
  unfold read report
  dsimp only
  rw [idx]
  simp only [if_pos length.symm, TourSwitchParse.matrix]

theorem outside_iff (raw : Word) : read raw = .outside ↔ ¬ Domain raw := by
  constructor
  · rintro outside ⟨m, len, within⟩
    rw [read_at raw m len, inspect_value, if_pos ((guard_iff ..).2 within)] at outside
    cases h : select (number m).symm (TourSwitchParse.matrix (Size m) raw) <;>
      simp [h, output] at outside
  · intro no
    let m := parameter raw.length
    by_cases len : raw.length = Size m * Size m
    · rw [read_at raw m len, inspect_value, if_neg]
      exact fun guard => no ⟨m, len, (guard_iff ..).1 guard⟩
    · simp [read, report, m, Ne.symm len]

theorem no_iff (raw : Word) :
    read raw = .noTour ↔ ∃ m, DomainAt m raw ∧
      ¬ Hamiltonian (TourSwitchParse.matrix (Size m) raw) := by
  constructor
  · intro result
    have domain : Domain raw := by
      by_contra absent
      rw [(outside_iff raw).2 absent] at result
      contradiction
    obtain ⟨m, len, within⟩ := domain
    refine ⟨m, ⟨len, within⟩, ?_⟩
    rw [read_at raw m len, inspect_value, if_pos ((guard_iff ..).2 within)] at result
    intro ham
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp ((select_complete _ _ within).2 ham)
    rw [found] at result
    contradiction
  · rintro ⟨m, ⟨len, within⟩, no⟩
    rw [read_at raw m len, inspect_value, if_pos ((guard_iff ..).2 within)]
    cases res : select (number m).symm (TourSwitchParse.matrix (Size m) raw) with
    | none => rfl
    | some w => exact False.elim (no ((select_complete _ _ within).1 (by simp [res])))

theorem tour_iff (raw : Word) :
    (∃ flags next, read raw = .tour flags next) ↔
      ∃ m, DomainAt m raw ∧ Hamiltonian (TourSwitchParse.matrix (Size m) raw) := by
  constructor
  · rintro ⟨flags, next, hit⟩
    have domain : Domain raw := by
      by_contra absent
      rw [(outside_iff raw).2 absent] at hit
      contradiction
    obtain ⟨m, ok⟩ := domain
    refine ⟨m, ok, ?_⟩
    by_contra no
    rw [(no_iff raw).2 ⟨m, ok, no⟩] at hit
    contradiction
  · rintro ⟨m, ⟨len, within⟩, ham⟩
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp ((select_complete _ _ within).2 ham)
    rw [read_at raw m len, inspect_value, if_pos ((guard_iff ..).2 within), found]
    exact ⟨_, _, rfl⟩

/-- The switches and original-vertex successors returned on a positive
word specify the same tour, and every one of its edges is present. -/
theorem stored (raw : Word) (flags : List (Option Bool)) (next : List ℕ)
    (result : read raw = .tour flags next) :
    ∃ (m : ℕ) (s : Vector (Option Bool) (m+1)), DomainAt m raw ∧ flags = s.toList ∧
      let p := successor (number m).symm (marks s.get)
      next = List.ofFn (fun i => (p i).val) ∧
      Cover (TourSwitchParse.matrix (Size m) raw) p ∧ p.IsCycleOn Set.univ := by
  obtain ⟨m, ⟨len, within⟩, _⟩ := (tour_iff raw).1 ⟨_, _, result⟩
  rw [read_at raw m len, inspect_value, if_pos ((guard_iff ..).2 within)] at result
  cases hit : select (number m).symm (TourSwitchParse.matrix (Size m) raw) with
  | none => rw [hit] at result; contradiction
  | some w =>
    rw [hit] at result
    cases result
    have valid := select_sound _ _ _ hit
    exact ⟨m, w.settings, ⟨len, within⟩, rfl,
      congrArg List.ofFn (funext fun i => congrArg Fin.val (valid.1 i)), valid.2⟩

theorem read_bound (raw : Word) : (report raw).rawReads ≤ 5*raw.length := by
  unfold report
  dsimp only
  split <;> rename_i h
  · have row := (Nat.le_mul_self (Size (parameter raw.length))).trans h.le
    unfold inspect
    split <;> simp only [h] <;> dsimp only [Size] at row ⊢ <;> omega
  · exact Nat.zero_le _

theorem work (raw : Word) : (report raw).work ≤ 800*(raw.length+1) := by
  unfold report
  dsimp only
  split <;> rename_i h
  · have row := (Nat.le_mul_self (Size (parameter raw.length))).trans h.le
    unfold inspect
    split <;> simp only [h, TourSwitchRawBranch.sideAllowance] <;>
      dsimp only [Size] at row ⊢ <;> omega
  · dsimp only [TourSwitchRawBranch.sideAllowance]
    omega

end PhysicalPnp.TourSwitchPairedPruned
