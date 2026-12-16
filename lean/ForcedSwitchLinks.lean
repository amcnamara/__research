import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.ByContra

/-! The central position is k. Absorb local signs into the two arms so
that the required value on both is k. The two columns on an arm have
opposite values in the release test. -/
namespace ForcedSwitchLinks
open Finset

def onArm (v : Bool → Bool) (k : Bool) : Prop := ∀ a, v a = k

/-- In a release trial, exactly one column on each side disagrees with k.
A failure for every pair of orientations forces every one of the eight
specific forbidden triples. -/
theorem eight (printed : Bool → Bool → Bool → Prop)
    (blocked : ∀ (k : Bool) (u v : Bool → Bool), u false ≠ u true → v false ≠ v true →
      ∃ a b, u a ≠ k ∧ v b ≠ k ∧ printed k a b) :
    ∀ k a b, printed k a b := by
  intro k a b
  let arm (s t : Bool) := if s = t then !k else k
  have opp : ∀ x, arm x false ≠ arm x true := by
    intro x
    cases k <;> cases x <;> simp [arm]
  obtain ⟨i, j, fi, fj, row⟩ := blocked k _ _ (opp a) (opp b)
  have ai : a = i := by
    by_contra h
    exact fi (if_neg h)
  have bj : b = j := by
    by_contra h
    exact fj (if_neg h)
  exact ai.symm ▸ bj.symm ▸ row

/-- Passing all the printed rows is exactly a choice of whole switches. -/
theorem edge (u v : Bool → Bool) (k : Bool) :
    (∀ a b, u a = k ∨ v b = k) ↔ onArm u k ∨ onArm v k := by
  constructor
  · intro h
    by_cases X : onArm u k
    · exact .inl X
    unfold onArm at X
    obtain ⟨a, ha⟩ := not_forall.mp X
    exact .inr (fun b => (h a b).resolve_left ha)
  · rintro (hu|hv) a b
    · exact .inl (hu a)
    · exact .inr (hv b)

/-- At a remaining failure, the two protecting pairs cannot both be
the shared pair. The single c belongs to the forced triple. Any other
site one guesses in this row lies on the true group {a,b,d}. -/
theorem repairSite {α : Type*} [DecidableEq α]
    (a b c d : α) (row : Finset α) (hr : row.card ≤ 3)
    (adu : a ≠ d) (bdu : b ≠ d) (cdu : c ≠ d)
    (hd : a ≠ b) (ha : a ≠ c) (hb : b ≠ c)
    (selected : (a ∈ row ∧ b ∈ row) ∨ (a ∈ row ∧ c ∈ row) ∨ (b ∈ row ∧ c ∈ row))
    (actual : (a ∈ row ∧ b ∈ row) ∨ (a ∈ row ∧ d ∈ row) ∨ (b ∈ row ∧ d ∈ row))
    (conflict : a ∈ row → b ∈ row → c ∈ row ∨ d ∈ row)
    (s : α) (hs : s ∈ row) (sc : s ≠ c) :
    s = a ∨ s = b ∨ s = d := by
  by_contra! h
  have no4 (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (sx : s ≠ x) (sy : s ≠ y) (sz : s ≠ z)
      (hx : x ∈ row) (hy : y ∈ row) (hz : z ∈ row) : False := by
    have sub : ({s,x,y,z} : Finset α) ⊆ row := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> assumption
    have big := (card_le_card sub).trans hr
    simp [sx, sy, sz, xy, xz, yz] at big
  have h1 : a ∈ row → b ∈ row → False := by
    intro i j
    rcases conflict i j with k|k
    · exact no4 a b c hd ha hb h.1 h.2.1 sc i j k
    · exact no4 a b d hd adu bdu h.1 h.2.1 h.2.2 i j k
  rcases selected with ⟨i,j⟩|⟨i,k⟩|⟨j,k⟩
  · exact h1 i j
  · rcases actual with ⟨_,j⟩|⟨_,l⟩|⟨j,_⟩
    · exact h1 i j
    · exact no4 a c d ha adu cdu h.1 sc h.2.2 i k l
    · exact h1 i j
  · rcases actual with ⟨i,_⟩|⟨i,_⟩|⟨_,l⟩
    · exact h1 i j
    · exact h1 i j
    · exact no4 b c d hb bdu cdu h.2.1 sc h.2.2 j k l

#print axioms eight
#print axioms edge
#print axioms repairSite
end ForcedSwitchLinks
