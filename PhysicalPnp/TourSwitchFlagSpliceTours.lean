import PhysicalPnp.TourSwitchFlagSplice

/-! Ordinary graph covers are the choices constant on each orbit of the
relative permutation. Subdivision at two different orbits identifies their
choices, without changing any tour made with those choices. The equivalence
retains any predicate on the remaining switches, so it can be iterated. -/
namespace PhysicalPnp.TourSwitchFlagSplice

open Equiv Equiv.Perm
variable {V : Type*}

def Legal (A B q : Perm V) : Prop := ∀ x, q x=A x ∨ q x=B x

def switched (h : Perm V) (f : V → Bool) (stable : Stable h f) : Perm V where
  toFun x := if f x then h x else x
  invFun x := if f x then h.symm x else x
  left_inv x := by cases b : f x <;> simp [b,stable x]
  right_inv x := by
    have back : f (h.symm x)=f x := by simpa using (stable (h.symm x)).symm
    cases b : f x <;> simp [b,back]

def choose (A B : Perm V) (f : V → Bool) (stable : Stable (relative A B) f) : Perm V :=
  A * switched (relative A B) f stable

theorem choose_apply (A B : Perm V) (f : V → Bool) (stable : Stable (relative A B) f) (x : V) :
    choose A B f stable x = if f x then B x else A x := by
  cases h : f x <;> simp [choose,switched,relative,mul_apply,h]

theorem choose_legal (A B : Perm V) (f : V → Bool) (stable : Stable (relative A B) f) :
    Legal A B (choose A B f stable) := by
  intro x
  rw [choose_apply]
  cases f x <;> simp

theorem extract [Finite V] [DecidableEq V] (A B q : Perm V) (legal : Legal A B q) :
    ∃ (f : V → Bool) (stable : Stable (relative A B) f), q=choose A B f stable := by
  let h := relative A B
  let f (x : V) := decide (q x ≠ A x)
  have twist (x : V) : A (h x)=B x := A.apply_symm_apply _
  have next (x : V) (changed : q x≠A x) : q (h x)≠A (h x) := by
    intro fixed
    have alt := (legal x).resolve_left changed
    have back : h x=x := q.injective (fixed.trans ((twist x).trans alt.symm))
    exact changed (alt.trans ((twist x).symm.trans (congrArg A back)))
  have keep {x y : V} (same : h.SameCycle x y) (hx : q x≠A x) : q y≠A y := by
    obtain ⟨t,rfl⟩ := same.exists_nat_pow_eq
    clear same
    induction t with
    | zero => exact hx
    | succ t ih => rw [pow_succ',mul_apply]; exact next _ ih
  have stable : Stable h f := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    exact ⟨keep (SameCycle.rfl.apply_left),next x⟩
  refine ⟨f,stable,Equiv.ext fun x => ?_⟩
  rw [choose_apply]
  by_cases changed : q x≠A x
  · simpa [f,changed] using (legal x).resolve_left changed
  · simp [f,not_ne_iff.mp changed]

def FlagTour (A B : Perm V) (P : (V → Bool) → Prop) : Prop :=
  ∃ (f : V → Bool) (h : Stable (relative A B) f), P f ∧ (choose A B f h).IsCycleOn Set.univ

def OrdinaryTour (A B : Perm V) : Prop := ∃ q, Legal A B q ∧ q.IsCycleOn Set.univ

theorem ordinary_iff [Finite V] [DecidableEq V] (A B : Perm V) :
    OrdinaryTour A B ↔ FlagTour A B (fun _ => True) := by
  constructor
  · rintro ⟨q,legal,tour⟩
    obtain ⟨f,h,rfl⟩ := extract A B q legal
    exact ⟨f,h,True.intro,tour⟩
  · rintro ⟨f,h,_,tour⟩
    exact ⟨_,choose_legal A B f h,tour⟩

variable [DecidableEq V]

/-- Subdivision preserves the selected permutation, including the new
vertex, for any coherent settings on the two original rows. -/
theorem choose_insert (A B : Perm V) (a b : V) (f : V → Bool) (F : Option V → Bool)
    (old : Stable (relative A B) f) (new : Stable (relative (insert A a) (insert B b)) F)
    (restrict : ∀ x, F (some x)=f x) (fresh : F none=f a) (same : f a=f b) :
    choose (insert A a) (insert B b) F new =
      insert (choose A B f old) (if f a then b else a) := by
  apply Equiv.ext
  intro u
  cases u with
  | none =>
    rw [choose_apply,fresh]
    cases atA : f a <;> simp [atA,←same,choose_apply]
  | some x =>
    rw [choose_apply,restrict]
    by_cases left : x=a
    · subst x
      cases bit : f a
      · simp [bit]
      · by_cases eq : a=b
        · subst b; simp [bit]
        · simp [bit,insert_else _ eq,choose_apply]
    · by_cases right : x=b
      · subst x
        have eb : b ≠ a := left
        cases bit : f a <;> simp [bit,←same,insert_else _ eb,choose_apply]
      · cases atA : f a <;> cases bit : f x <;>
          simp [atA,bit,insert_else _ left,insert_else _ right,choose_apply]

/-- Any pre-existing constraints on old ports are carried through the
surgery; its single new effect is equality of the two selected flags. -/
theorem constrained_iff [Finite V] (A B : Perm V) (a b : V)
    (apart : ¬(relative A B).SameCycle a b) (P : (V → Bool) → Prop) :
    FlagTour (insert A a) (insert B b) (fun F => P (F ∘ some)) ↔
      FlagTour A B (fun f => P f ∧ f a=f b) := by
  constructor
  · rintro ⟨F,new,pred,tour⟩
    have S := (stable_iff (relative A B) a b apart F).1 (relative_insert A B a b ▸ new)
    let f := F ∘ some
    have eq := choose_insert A B a b f F S.1 new (fun _=>rfl) S.2.2 S.2.1
    exact ⟨f,S.1,⟨pred,S.2.1⟩,(insert_tour ..).1 (eq ▸ tour)⟩
  · rintro ⟨f,old,⟨pred,same⟩,tour⟩
    let F (u : Option V) := f (u.getD a)
    have new : Stable (relative (insert A a) (insert B b)) F := by
      rw [relative_insert,stable_iff _ _ _ apart]
      exact ⟨old,same,rfl⟩
    refine ⟨F,new,pred,?_⟩
    rw [choose_insert A B a b f F old new (fun _=>rfl) rfl same]
    exact (insert_tour ..).2 tour

theorem tour_iff [Finite V] (A B : Perm V) (a b : V)
    (apart : ¬(relative A B).SameCycle a b) :
    OrdinaryTour (insert A a) (insert B b) ↔ FlagTour A B (fun f => f a=f b) := by
  letI := Fintype.ofFinite V
  rw [ordinary_iff]
  simpa [FlagTour] using constrained_iff A B a b apart (fun _ => True)

end PhysicalPnp.TourSwitchFlagSplice
