import PhysicalPnp.SignedCutFlowSearch
import Mathlib.Data.Fintype.Powerset

/-! Count the Boolean extensions of a list of possibly repeated or inconsistent pins. -/
namespace PhysicalPnp.ClauseViolationMoments

abbrev Pins (n : ℕ) := List (Fin n × Bool)

def Extends (pins : Pins n) (x : Fin n → Bool) : Prop := ∀ p ∈ pins, x p.1 = p.2

instance (pins : Pins n) (x : Fin n → Bool) : Decidable (Extends pins x) := by
  unfold Extends
  infer_instance

theorem extends_cons (p : Fin n × Bool) (pins : Pins n) (x : Fin n → Bool) :
    Extends (p :: pins) x ↔ x p.1 = p.2 ∧ Extends pins x := by
  simp [Extends]

def names (pins : Pins n) : Finset (Fin n) := (pins.map Prod.fst).toFinset

theorem mem_names {pins : Pins n} {i : Fin n} :
    i ∈ names pins ↔ ∃ p ∈ pins, p.1 = i := by simp [names]

structure Summary where
  ok : Bool
  distinct : ℕ
  scans : ℕ

/-- Count each visited head and each tail entry inspected in the key lookup. -/
def analyze : Pins n → Summary
  | [] => ⟨true, 0, 0⟩
  | p :: ps =>
    let tail := analyze ps
    let hit := SignedCutFlow.firstProbe (fun q => q.1 == p.1) ps
    match hit.1 with
    | none => ⟨tail.ok, tail.distinct + 1, tail.scans + hit.2 + 1⟩
    | some q => ⟨tail.ok && (q.2 == p.2), tail.distinct, tail.scans + hit.2 + 1⟩

private theorem missing {p : Fin n × Bool} {ps : Pins n}
    (miss : ps.find? (fun q => q.1 == p.1) = none) : p.1 ∉ names ps := by
  intro h
  obtain ⟨q,hq,hkey⟩ := mem_names.mp h
  exact (List.find?_eq_none.mp miss q hq) (by simpa using hkey)

theorem analyze_ok (pins : Pins n) : (analyze pins).ok = true ↔ ∃ x, Extends pins x := by
  induction pins with
  | nil => simp [analyze, Extends]
  | cons p ps ih =>
    simp only [analyze, SignedCutFlow.firstProbe_eq]
    cases hit : ps.find? (fun q => q.1 == p.1) with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨x,hx⟩
        refine ⟨Function.update x p.1 p.2, (extends_cons ..).2 ⟨by simp, ?_⟩⟩
        intro q hq
        have ne : q.1 ≠ p.1 := fun h => missing hit (mem_names.mpr ⟨q,hq,h⟩)
        simpa [Function.update_of_ne ne] using hx q hq
      · rintro ⟨x,hx⟩
        exact ⟨x, ((extends_cons ..).1 hx).2⟩
    | some q =>
      have hq := List.mem_of_find?_eq_some hit
      have key : q.1 = p.1 := by simpa using List.find?_some hit
      simp only [Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨⟨x,hx⟩, eq⟩
        exact ⟨x,(extends_cons ..).2 ⟨key ▸ (hx q hq).trans eq,hx⟩⟩
      · rintro ⟨x,hx⟩
        obtain ⟨value,tail⟩ := (extends_cons ..).1 hx
        exact ⟨⟨x,tail⟩,(tail q hq).symm.trans (key ▸ value)⟩

theorem analyze_distinct (pins : Pins n) : (analyze pins).distinct = (names pins).card := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    have insert : names (p::ps) = insert p.1 (names ps) := by simp [names]
    simp only [analyze, SignedCutFlow.firstProbe_eq, insert]
    cases hit : ps.find? (fun q => q.1 == p.1) with
    | none => simp [Finset.card_insert_of_not_mem (missing hit), ih]
    | some q =>
      have key : q.1 = p.1 := by simpa using List.find?_some hit
      have seen := mem_names.mpr ⟨q,List.mem_of_find?_eq_some hit,key⟩
      simpa [Finset.insert_eq_of_mem seen] using ih

theorem analyze_scans (pins : Pins n) : (analyze pins).scans ≤ (pins.length + 1)^2 := by
  induction pins with
  | nil => simp [analyze]
  | cons p ps ih =>
    have cost := SignedCutFlow.firstProbe_le (fun q : Fin n × Bool => q.1 == p.1) ps
    simp only [analyze, List.length_cons]
    split <;> dsimp <;> nlinarith

private def freeEquiv (pins : Pins n) (a : Fin n → Bool) (ha : Extends pins a) :
    {x // Extends pins x} ≃ (↥(names pins)ᶜ → Bool) where
  toFun x i := x.val i.val
  invFun q := ⟨fun i => if h : i ∈ names pins then a i else q ⟨i,Finset.mem_compl.mpr h⟩,
    fun p hp => by simp [mem_names.mpr ⟨p,hp,rfl⟩, ha p hp]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ names pins
    · obtain ⟨p,hp,rfl⟩ := mem_names.mp h
      simp [h, ha p hp, x.property p hp]
    · simp [h]
  right_inv q := by
    funext i
    simp [Finset.mem_compl.mp i.property]

/-- Executable count; an inconsistent list has no extensions. -/
def extensions (pins : Pins n) : ℕ :=
  let s := analyze pins
  if s.ok then 2^(n-s.distinct) else 0

theorem extensions_eq (pins : Pins n) :
    extensions pins = ∑ x : Fin n → Bool, if Extends pins x then 1 else 0 := by
  classical
  by_cases h : (analyze pins).ok = true
  · obtain ⟨a,ha⟩ := (analyze_ok pins).mp h
    have eq := Fintype.card_congr (freeEquiv pins a ha)
    rw [Fintype.card_subtype] at eq
    simpa [extensions,h,analyze_distinct,Fintype.card_fun] using eq.symm
  · have none (x : Fin n → Bool) : ¬Extends pins x := fun hx => h ((analyze_ok pins).mpr ⟨x,hx⟩)
    simp [extensions, h, none]

end PhysicalPnp.ClauseViolationMoments
