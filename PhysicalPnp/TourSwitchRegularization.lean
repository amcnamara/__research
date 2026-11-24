import PhysicalPnp.TourSwitchSATSuccessor
import Mathlib.GroupTheory.Perm.Option

/-! Contract a forced edge in a directed Hamiltonian instance. Incoming
arcs use the entry endpoint and outgoing arcs use the exit endpoint. Both
maps on the remaining rows and columns are injections, so this operation
applies directly to simple Boolean adjacency. The forced-edge rule appears
in Mikhail Rudoy, MIT thesis (2017), Lemma 2.42,
https://erikdemaine.org/theses/mrudoy.pdf . -/
namespace PhysicalPnp.TourSwitchRegularization

open Equiv Equiv.Perm
abbrev Graph (V : Type*) := V → V → Bool
def Cover (A : Graph V) (p : Perm V) := ∀i,A i (p i)=true
def HasTour (A : Graph V) := ∃p : Perm V,Cover A p ∧ p.IsCycleOn Set.univ

private theorem map_orbit {X Y : Type*} [Finite X] (p : Perm X) (q : Perm Y) (map : X → Y)
    (step : ∀x,q.SameCycle (map x) (map (p x))) {x y : X} (same : p.SameCycle x y) :
    q.SameCycle (map x) (map y) := by
  obtain ⟨k,rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction k with
  | zero => exact SameCycle.rfl
  | succ k ih =>
    rw [pow_succ',mul_apply]
    exact ih.trans (step _)

private theorem all_orbits (p : Perm V) : p.IsCycleOn Set.univ ↔ ∀i j,p.SameCycle i j :=
  ⟨fun h i j => h.2 (Set.mem_univ i) (Set.mem_univ j),
   fun h => ⟨p.bijective.bijOn_univ,fun i _ j _ => h i j⟩⟩

variable {V : Type*} [DecidableEq V]

/-- Insert the new vertex `none` immediately after `some u`. -/
def splice (u : V) (q : Perm V) : Perm (Option V) := q.optionCongr * Equiv.swap (some u) none

@[simp] theorem splice_none (u : V) (q : Perm V) : splice u q none=some (q u) := by
  simp [splice,mul_apply]

@[simp] theorem splice_start (u : V) (q : Perm V) : splice u q (some u)=none := by
  simp [splice,mul_apply]

theorem splice_else (u i : V) (q : Perm V) (other : i≠u) : splice u q (some i)=some (q i) := by
  simp [splice,mul_apply,Equiv.swap_apply_of_ne_of_ne (by simpa using other : some i≠some u) (Option.some_ne_none i)]

/-- The original source position for a contracted outgoing edge. Incoming
edges always target `some j`. -/
def exit (u i : V) : Option V := if i=u then none else some i

theorem exit_injective (u : V) : Function.Injective (exit u) := by
  intro i j h
  by_cases hi : i=u <;> by_cases hj : j=u <;> simp_all [exit]

theorem splice_exit (u i : V) (q : Perm V) : splice u q (exit u i)=some (q i) := by
  by_cases h : i=u
  · simp [exit,h]
  · simp [exit,h,splice_else u i q h]

/-- Every permutation using the designated edge is uniquely recovered by
deleting the intermediate vertex. -/
theorem restore (p : Perm (Option V)) (u : V) (uses : p (some u)=none) : splice u p.removeNone=p := by
  apply Equiv.ext
  intro x
  cases x with
  | none => rw [splice_none,p.removeNone_none uses]
  | some i =>
    by_cases h : i=u
    · simp [h,uses]
    · rw [splice_else _ _ _ h]
      cases dest : p (some i) with
      | none => exact (h (Option.some_injective _ (p.injective (dest.trans uses.symm)))).elim
      | some j => exact (p.removeNone_some ⟨j,dest⟩).trans dest

theorem splice_cycle [Fintype V] (u : V) (q : Perm V) :
    (splice u q).IsCycleOn Set.univ ↔ q.IsCycleOn Set.univ := by
  let p := splice u q
  rw [all_orbits,all_orbits]
  constructor
  · intro h i j
    have step (x : Option V) : q.SameCycle (x.getD u) ((p x).getD u) := by
      cases x with
      | none => simpa [p] using (SameCycle.rfl.apply_right : q.SameCycle u (q u))
      | some k =>
        by_cases hk : k=u
        · subst k; simpa [p] using (SameCycle.rfl : q.SameCycle u u)
        · simpa [p,splice_else u k q hk] using (SameCycle.rfl.apply_right : q.SameCycle k (q k))
    exact map_orbit p q (·.getD u) step (h (some i) (some j))
  · intro h
    have edge : p.SameCycle (some u) none := by
      simpa [p] using (SameCycle.rfl.apply_right : p.SameCycle (some u) (p (some u)))
    have head : p.SameCycle none (some (q u)) := by
      simpa [p] using (SameCycle.rfl.apply_right : p.SameCycle none (p none))
    have step (i : V) : p.SameCycle (some i) (some (q i)) := by
      by_cases hi : i=u
      · subst i; exact edge.trans head
      · simpa [p,splice_else u i q hi] using (SameCycle.rfl.apply_right : p.SameCycle (some i) (p (some i)))
    have join (x : Option V) : p.SameCycle x (some (x.getD u)) := by
      cases x with
      | none => exact edge.symm
      | some i => exact SameCycle.rfl
    intro x y
    exact (join x).trans ((map_orbit q p some step (h _ _)).trans (join y).symm)

def contract (A : Graph (Option V)) (u : V) : Graph V := fun i j => A (exit u i) (some j)

theorem splice_cover (A : Graph (Option V)) (u : V) (q : Perm V) :
    Cover A (splice u q) ↔ A (some u) none=true ∧ Cover (contract A u) q := by
  constructor
  · intro h
    refine ⟨by simpa using h (some u),fun i => ?_⟩
    simpa [contract,splice_exit] using h (exit u i)
  · rintro ⟨arc,rest⟩ x
    cases x with
    | none => simpa [contract,exit] using rest u
    | some i =>
      by_cases h : i=u
      · simpa [h] using arc
      · simpa [contract,exit,h,splice_else u i q h] using rest i

/-- The legality assumption can be established from either the unique
outgoing arc of `some u` or the unique incoming arc of `none`. -/
theorem contract_iff [Fintype V] (A : Graph (Option V)) (u : V) (arc : A (some u) none=true)
    (forced : ∀p : Perm (Option V),Cover A p → p (some u)=none) :
    HasTour (contract A u) ↔ HasTour A := by
  constructor
  · rintro ⟨q,c,h⟩
    exact ⟨splice u q,(splice_cover A u _).mpr ⟨arc,c⟩,(splice_cycle u _).mpr h⟩
  · rintro ⟨p,c,h⟩
    have equal := restore p u (forced p c)
    exact ⟨p.removeNone,((splice_cover A u _).mp (equal.symm ▸ c)).2,(splice_cycle u _).mp (equal.symm ▸ h)⟩

omit [DecidableEq V] in
theorem forced_by_row (A : Graph (Option V)) (u : V) (unique : ∀j,A (some u) j=true → j=none)
    (p : Perm (Option V)) (cover : Cover A p) : p (some u)=none := unique _ (cover _)

omit [DecidableEq V] in
theorem forced_by_column (A : Graph (Option V)) (u : V) (unique : ∀i,A i none=true → i=some u)
    (p : Perm (Option V)) (cover : Cover A p) : p (some u)=none := by
  have h : A (p.symm none) none=true := by simpa using cover (p.symm none)
  rw [←unique _ h,p.apply_symm_apply]

end PhysicalPnp.TourSwitchRegularization
