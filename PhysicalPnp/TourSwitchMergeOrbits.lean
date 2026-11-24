import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic

/-! Switching predecessors a,b exchanges their successors. When a and b
belong to different cycles the new permutation connects them and retains
every old orbit relation. Fixed points count as one-vertex cycles. -/
namespace PhysicalPnp.TourSwitchMerge

open Equiv Equiv.Perm
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Permutation (n : ℕ) := Perm (Fin n)

/-- Only the outgoing choices at the two listed source vertices change. -/
def switch (p : Permutation n) (e : Pair n) := p * Equiv.swap e.1 e.2

def applyPairs (p : Permutation n) (picks : List (Pair n)) := picks.foldl switch p

def Refines (p q : Permutation n) : Prop := ∀ ⦃x y⦄,p.SameCycle x y → q.SameCycle x y

theorem refines_of_arrows (p q : Permutation n) (arrows : ∀x,q.SameCycle x (p x)) : Refines p q := by
  intro x y same
  obtain ⟨k,rfl⟩:=same.exists_nat_pow_eq
  clear same
  induction k with
  | zero=>exact SameCycle.rfl
  | succ k ih=>
    rw [pow_succ',mul_apply]
    exact ih.trans (arrows _)

/-- Any larger partition into cycles that contains both ends of the
switch remains closed under the switched permutation, even for a split. -/
theorem switch_within (p q : Permutation n) (e : Pair n) (old : Refines p q) (ends : q.SameCycle e.1 e.2) :
    Refines (switch p e) q := by
  apply refines_of_arrows
  intro j
  have path : q.SameCycle j (Equiv.swap e.1 e.2 j) := by
    by_cases left : j=e.1
    · simpa only [left,Equiv.swap_apply_left] using ends
    by_cases right : j=e.2
    · simpa only [right,Equiv.swap_apply_right] using ends.symm
    rw [Equiv.swap_apply_of_ne_of_ne left right]
  exact path.trans (old (SameCycle.rfl.apply_right))

/-- The edge leaving b now goes to p(a). Following the old a-cycle from
there must reach a, since b never lay on that cycle. -/
theorem joined (p : Permutation n) (e : Pair n) (different : ¬p.SameCycle e.1 e.2) :
    (switch p e).SameCycle e.1 e.2 := by
  let q:=switch p e
  change q.SameCycle e.1 e.2
  by_contra separate
  have first : q.SameCycle e.2 (p e.1) := by
    have h : q.SameCycle e.2 (q e.2) := SameCycle.rfl.apply_right
    simpa only [q,switch,mul_apply,Equiv.swap_apply_right] using h
  have follows (k : ℕ) : q.SameCycle e.2 ((p^k) (p e.1)) := by
    induction k with
    | zero=>exact first
    | succ k ih=>
      let z:=(p^k) (p e.1)
      have outsideA : z≠e.1 := fun eq=>separate ((eq ▸ ih : q.SameCycle e.2 e.1).symm)
      have inOld : p.SameCycle e.1 z := SameCycle.rfl.apply_right.pow_right
      have outsideB : z≠e.2 := fun eq=>different (eq ▸ inOld)
      have step : q z=p z := by simp only [q,switch,mul_apply,Equiv.swap_apply_of_ne_of_ne outsideA outsideB]
      rw [pow_succ',mul_apply]
      exact ih.trans (step ▸ (SameCycle.rfl.apply_right : q.SameCycle z (q z)))
  obtain ⟨k,returns⟩:=(SameCycle.rfl.apply_left : p.SameCycle (p e.1) e.1).exists_nat_pow_eq
  exact separate ((returns ▸ follows k : q.SameCycle e.2 e.1).symm)

theorem switch_refines (p : Permutation n) (e : Pair n) (different : ¬p.SameCycle e.1 e.2) :
    Refines p (switch p e) := by
  let q:=switch p e
  have same : Refines q q := fun _ _ h=>h
  have bound:=switch_within q q e same (joined p e different)
  simpa [q,switch,mul_assoc] using bound

/-- An orbit query needs only n inspected vertices, even when the order of
the permutation greatly exceeds n. -/
theorem sameCycle_iff_bounded (p : Permutation n) (a b : Fin n) :
    p.SameCycle a b ↔ ∃k<n,(p^k) a=b := by
  constructor
  · intro h
    by_cases fixed : p a=a
    · exact ⟨0,by have := a.isLt; omega,h.eq_of_left fixed⟩
    obtain ⟨k,small,eq⟩:=h.exists_pow_eq_of_mem_support (mem_support.mpr fixed)
    have bound : (p.cycleOf a).support.card≤n := by simpa using (p.cycleOf a).support.card_le_univ
    exact ⟨k,small.trans_le bound,eq⟩
  · rintro ⟨k,_,rfl⟩
    exact SameCycle.rfl.pow_right

end PhysicalPnp.TourSwitchMerge
