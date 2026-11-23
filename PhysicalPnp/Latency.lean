import PhysicalPnp.Locality
import PhysicalPnp.FiniteObservation

/-! A sharp causal latency test with the ordinary contiguous input layout. -/

namespace PhysicalPnp.Latency

def anyBit (x : Word) : Bool := x.any id

private theorem fold_or (x : Word) (seen : Bool) :
    x.foldl (fun a b => a || b) seen = (seen || anyBit x) := by
  induction x generalizing seen with
  | nil => simp [anyBit]
  | cons b bs ih => simp [anyBit, ih, Bool.or_assoc]

/-- This latency test already has a linear-time deterministic tape decider. -/
theorem anyBit_inP : InP anyBit := by
  obtain ⟨M, correct⟩ := FiniteObservation.linear_scanner false (fun a b => a || b) id
  refine ⟨M, Polynomial.X + 1, fun x => ?_⟩
  simpa [fold_or] using correct x

private def lastInput (n : ℕ) (b : Bool) : Word := List.replicate n false ++ [b]

private theorem layout_before_last (n : ℕ) (b : Bool) (i : ℤ) (hi : i < n) :
    layout (lastInput n b) [] i = if i < 0 then .blank else .bit false := by
  by_cases hn : i < 0
  · simp [layout, hn]
  · have h : i.toNat < n := by omega
    simp [layout, hn, lastInput, List.getElem?_append, h]

/-- Changing a bit t+1 or more sites away has no observable effect by tick t. -/
private theorem last_collision (D : LocalDevice) {n t : ℕ} (ht : t < n) :
    D.output (lastInput n false) t = D.output (lastInput n true) t := by
  apply congrArg D.read
  apply causal_cone
  intro j _ hi
  have hj : j < n := by omega
  simp only [LocalDevice.start, layout_before_last n _ j hj]

/-- A clock that decides OR on all words of length n+1 must allow n ticks. -/
theorem anyBit_latency_lower (D : LocalDevice) (n t : ℕ)
    (correct : ∀ x : Word, x.length = n + 1 → D.output x t = anyBit x) : n ≤ t := by
  by_contra! h
  have eq := last_collision D h
  rw [correct _ (by simp [lastInput]), correct _ (by simp [lastInput])] at eq
  simp [lastInput, anyBit] at eq

def loadBit : Mark → Bool
  | .bit b => b
  | _ => false

def flood : LocalDevice where
  State := Bool
  load := fun _ => loadBit
  tick := fun a b c => a || b || c
  read := id
  quiescent := rfl

private theorem flood_reaches (row : ℤ → Bool) (t : ℕ) (i : ℤ) :
    evolve flood.tick row t i = true ↔
      ∃ j : ℤ, i - (t : ℤ) ≤ j ∧ j ≤ i + t ∧ row j = true := by
  induction t generalizing i with
  | zero =>
    simp only [evolve, Nat.cast_zero, sub_zero, add_zero]
    exact ⟨fun h => ⟨i, le_rfl, le_rfl, h⟩, fun ⟨j, hl, hu, hj⟩ => hl.antisymm hu ▸ hj⟩
  | succ t ih =>
    change ((_ || _ || _) = true) ↔ _
    simp only [Bool.or_eq_true, ih]
    constructor
    · rintro ((⟨j, hl, hu, hj⟩ | ⟨j, hl, hu, hj⟩) | ⟨j, hl, hu, hj⟩) <;>
        exact ⟨j, by omega, by omega, hj⟩
    · rintro ⟨j, hl, hu, hj⟩
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inl (Or.inl ⟨j, by omega, by omega, hj⟩)
      · exact Or.inl (Or.inr ⟨j, by omega, by omega, hj⟩)
      · exact Or.inr ⟨j, by omega, by omega, hj⟩

private theorem read_layout (x : Word) (i : ℕ) :
    loadBit (layout x [] (i : ℤ)) = (x[i]?).getD false := by
  have hpos : ¬ (i : ℤ) < 0 := by omega
  by_cases h : i < x.length
  · simp [layout, hpos, List.getElem?_append, h, List.getElem?_eq_getElem, loadBit]
  · have empty : x[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [layout, hpos, List.getElem?_append, h, empty]
    cases i - x.length <;> rfl

/-- The one-bit-per-cell OR rule attains the causal lower bound on every word,
including the empty word. -/
theorem anyBit_latency_attained (x : Word) : flood.output x (x.length - 1) = anyBit x := by
  apply Bool.eq_iff_iff.mpr
  change evolve flood.tick (flood.start x) (x.length - 1) 0 = true ↔ x.any id = true
  rw [flood_reaches, List.any_eq_true]
  constructor
  · rintro ⟨j, _, _, hbit⟩
    have hpos : 0 ≤ j := by
      by_contra! hn
      simp [LocalDevice.start, flood, layout, hn, loadBit] at hbit
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    change loadBit (layout x [] (i : ℤ)) = true at hbit
    rw [read_layout] at hbit
    cases he : x[i]? with
    | none => simp [he] at hbit
    | some b =>
      have hb : b = true := by simpa [he] using hbit
      exact ⟨b, List.mem_of_getElem? he, hb⟩
  · rintro ⟨b, hb, rfl : b = true⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    refine ⟨(i.val : ℤ), by omega, by omega, ?_⟩
    change loadBit (layout x [] (i.val : ℤ)) = true
    rw [read_layout, List.getElem?_eq_getElem i.isLt]
    exact hi

end PhysicalPnp.Latency
