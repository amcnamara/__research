import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-! Synchronize choices on two distinct switch orbits of a pair of
permutations. A single fresh vertex subdivides the off edge at one specified
source and the on edge at the other. Coherent tours carry the fresh vertex
on whichever of the two edges was selected. -/
namespace PhysicalPnp.TourSwitchFlagSplice

open Equiv Equiv.Perm

variable {V : Type*} [DecidableEq V]
def insert (p : Perm V) (a : V) : Perm (Option V) :=
  p.optionCongr * Equiv.swap (some a) none

@[simp] theorem insert_none (p : Perm V) (a : V) : insert p a none = some (p a) := by
  simp [insert,mul_apply,Equiv.optionCongr]

@[simp] theorem insert_at (p : Perm V) (a : V) : insert p a (some a) = none := by
  simp [insert,mul_apply,Equiv.optionCongr]

theorem insert_else (p : Perm V) {a u : V} (ne : u≠a) :
    insert p a (some u) = some (p u) := by
  rw [insert,mul_apply,Equiv.swap_apply_of_ne_of_ne (by simpa using ne) (by simp)]; rfl

def relative (A B : Perm V) := A⁻¹ * B

/-- The new relative switch, written just in terms of the old switch. -/
def splice (h : Perm V) (a b : V) : Perm (Option V) :=
  Equiv.swap (some a) none * h.optionCongr * Equiv.swap (some b) none

theorem relative_insert (A B : Perm V) (a b : V) :
    relative (insert A a) (insert B b) = splice (relative A B) a b := by
  have hh : (A.optionCongr)⁻¹ * B.optionCongr = (relative A B).optionCongr := by
    ext x; cases x <;> rfl
  simp only [relative,insert,mul_inv_rev,swap_inv,splice]
  rw [show A⁻¹ * B = relative A B by rfl,←hh]
  group

theorem splice_b (h : Perm V) (a b : V) : splice h a b (some b) = some a := by
  simp [splice,mul_apply,Equiv.optionCongr]

theorem splice_none (h : Perm V) {a b : V} (ne : h b≠a) :
    splice h a b none = some (h b) := by
  simp [splice,mul_apply,Equiv.optionCongr,Equiv.swap_apply_of_ne_of_ne (by simpa using ne :
    some (h b) ≠ some a) (by simp : some (h b) ≠ none)]

theorem splice_left (h : Perm V) {a b x : V} (xb : x≠b) (hx : h x=a) :
    splice h a b (some x) = none := by
  simp [splice,mul_apply,Equiv.optionCongr,
    Equiv.swap_apply_of_ne_of_ne (by simpa using xb : some x ≠ some b)
      (by simp : some x ≠ none),hx]

theorem splice_else (h : Perm V) {a b x : V} (xb : x≠b) (hx : h x≠a) :
    splice h a b (some x) = some (h x) := by
  simp [splice,mul_apply,Equiv.optionCongr,
    Equiv.swap_apply_of_ne_of_ne (by simpa using xb : some x ≠ some b) (by simp : some x ≠ none),
    Equiv.swap_apply_of_ne_of_ne (by simpa using hx : some (h x) ≠ some a) (by simp : some (h x) ≠ none)]

private theorem orbit_map {U W : Type*} [Finite U] (p : Perm U) (q : Perm W) (f : U → W)
    (step : ∀ x, q.SameCycle (f x) (f (p x))) {x y : U} (same : p.SameCycle x y) :
    q.SameCycle (f x) (f y) := by
  obtain ⟨t,rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction t with
  | zero => exact SameCycle.rfl
  | succ t ih => rw [pow_succ',mul_apply]; exact ih.trans (step _)

theorem insert_orbits [Finite V] (p : Perm V) (a x y : V) :
    (insert p a).SameCycle (some x) (some y) ↔ p.SameCycle x y := by
  letI := Fintype.ofFinite V
  constructor
  · apply orbit_map (insert p a) p (fun u => u.getD a)
    intro v
    cases v with
    | none => simpa using (SameCycle.rfl.apply_right : p.SameCycle a (p a))
    | some u =>
      by_cases h : u=a
      · subst u; simpa using (SameCycle.rfl : p.SameCycle a a)
      · simpa [insert_else p h] using (SameCycle.rfl.apply_right : p.SameCycle u (p u))
  · apply orbit_map p (insert p a) some
    intro v
    have step : (insert p a).SameCycle (some v) (insert p a (some v)) := SameCycle.rfl.apply_right
    by_cases h : v=a
    · subst v
      have extra : (insert p a).SameCycle none (insert p a none) := SameCycle.rfl.apply_right
      exact (by simpa using step : (insert p a).SameCycle (some a) none).trans (by simpa using extra)
    · simpa [insert_else p h] using step

theorem insert_tour [Finite V] (p : Perm V) (a : V) :
    (insert p a).IsCycleOn Set.univ ↔ p.IsCycleOn Set.univ := by
  constructor
  · intro h
    exact ⟨p.bijective.bijOn_univ,fun x _ y _ => (insert_orbits p a x y).1
      (h.2 (Set.mem_univ _) (Set.mem_univ _))⟩
  · intro h
    have reach (u : V) := (insert_orbits p a a u).2 (h.2 (Set.mem_univ a) (Set.mem_univ u))
    have all_ (u : Option V) : (insert p a).SameCycle (some a) u := by
      cases u with
      | some v => exact reach v
      | none => simpa using (SameCycle.rfl.apply_right :
          (insert p a).SameCycle (some a) (insert p a (some a)))
    exact ⟨(insert p a).bijective.bijOn_univ,fun x _ y _ => (all_ x).symm.trans (all_ y)⟩

def Stable {U W : Type*} (h : Perm U) (f : U → W) := ∀ x, f (h x)=f x

/-- A characterization for arbitrary colors. The restrictions on the old
vertices are exactly the old orbit equations and one additional equality.
The color of the fresh vertex is determined. -/
theorem stable_iff [Finite V] {W : Type*} (h : Perm V) (a b : V)
    (apart : ¬h.SameCycle a b) (F : Option V → W) :
    Stable (splice h a b) F ↔
      Stable h (F ∘ some) ∧ F (some a)=F (some b) ∧ F none=F (some a) := by
  have away {x : V} (inside : h.SameCycle b x) : h x≠a := fun eq =>
    apart ((eq ▸ inside.apply_right : h.SameCycle b a).symm)
  have hb := away (SameCycle.rfl : h.SameCycle b b)
  constructor
  · intro stable
    have ab : F (some a)=F (some b) := by simpa [splice_b] using stable (some b)
    have next : F (some (h b))=F none := by simpa [splice_none h hb] using stable none
    have joined : F none=F (some b) := by
      by_contra ne
      have visit (t : ℕ) : F (some ((h^t) (h b)))=F none := by
        induction t with
        | zero => exact next
        | succ t ih =>
          let x := (h^t) (h b)
          have xb : x≠b := fun eq => ne (ih.symm.trans (congrArg (fun z=>F (some z)) eq))
          have hx := away (SameCycle.rfl.apply_right.pow_right : h.SameCycle b x)
          have step : F (some (h x))=F (some x) := by simpa [splice_else h xb hx] using stable (some x)
          rw [pow_succ',mul_apply]
          exact step.trans ih
      obtain ⟨k,returns⟩ := (SameCycle.rfl.apply_left : h.SameCycle (h b) b).exists_nat_pow_eq
      exact ne (returns ▸ (visit k).symm)
    refine ⟨?_,ab,joined.trans ab.symm⟩
    intro x
    change F (some (h x))=F (some x)
    by_cases xb : x=b
    · subst x; exact next.trans joined
    by_cases hx : h x=a
    · have e : F none=F (some x) := by simpa [splice_left h xb hx] using stable (some x)
      rw [hx]; exact ab.trans (joined.symm.trans e)
    · simpa [splice_else h xb hx] using stable (some x)
  · rintro ⟨old,same,new⟩ u
    cases u with
    | none => rw [splice_none h hb]; exact (old b).trans (same.symm.trans new.symm)
    | some x =>
      by_cases xb : x=b
      · subst x; rw [splice_b]; exact same
      by_cases hx : h x=a
      · rw [splice_left h xb hx]; exact new.trans (by simpa [Function.comp_def,hx] using old x)
      · rw [splice_else h xb hx]; exact old x

end PhysicalPnp.TourSwitchFlagSplice
