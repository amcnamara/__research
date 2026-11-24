import PhysicalPnp.TourSwitchLayers

/-! In each three-lane layer exactly one of the three targets is forbidden
to each source and the forbidden targets form a matching. All legal local
bijections have the same sign. Changing the first layer alone changes the
return permutation, so two candidate covers suffice on a ring of any size. -/
namespace PhysicalPnp.TourSwitchThree

open Equiv Equiv.Perm TourSwitchLayers

abbrev Lane := Fin 3
abbrev Local := Perm Lane
abbrev Vertex (m : ℕ) := Fin (m+1) × Lane

def edge (forbid : Fin (m+1) → Local) (u v : Vertex m) : Bool :=
  decide (v.1 = finRotate (m+1) u.1 ∧ v.2 ≠ forbid u.1 u.2)

def Cover (forbid : Fin (m+1) → Local) (p : Perm (Vertex m)) : Prop := ∀ u, edge forbid u (p u) = true
def Tour (forbid : Fin (m+1) → Local) : Prop := ∃ p, Cover forbid p ∧ p.IsCycleOn Set.univ

def movesAll (p : Local) := decide (∀ i : Lane, p i ≠ i)

private theorem thirds : ∀ p : Local, (movesAll p = true ↔
    ∀ i j : Lane, ∃ t : Fin 3, (p ^ t.val) i = j) ∧
    (movesAll p = true ↔ sign p = 1 ∧ p ≠ 1) ∧
    (movesAll p = true → p = finRotate 3 ∨ p = (finRotate 3)⁻¹) := by decide +kernel

theorem moves_iff (p : Local) : movesAll p = true ↔ p.IsCycleOn Set.univ := by
  rw [(thirds p).1]
  constructor
  · intro visits
    refine ⟨p.bijective.bijOn_univ, fun i _ j _ => ?_⟩
    obtain ⟨t,eq⟩ := visits i j
    exact ⟨(t.val:ℤ), by rwa [zpow_natCast]⟩
  · intro tour i j
    have finite : p.IsCycleOn (↑(Finset.univ : Finset Lane)) := by simpa using tour
    obtain ⟨t, lt, eq⟩ := finite.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
    exact ⟨⟨t, by simpa using lt⟩, eq⟩

def first (f : Local) := f * finRotate 3
def second (f : Local) := f * (finRotate 3)⁻¹

theorem alternatives (f g : Local) : (∀ a, g a ≠ f a) ↔ g = first f ∨ g = second f := by
  constructor
  · intro allowed
    have deranged : movesAll (f⁻¹*g) = true := by
      apply decide_eq_true
      intro a same
      apply allowed a
      simpa only [mul_apply, apply_inv_self] using congrArg f same
    rcases (thirds _).2.2 deranged with h | h
    · exact Or.inl (by simpa [first] using congrArg (f * ·) h)
    · exact Or.inr (by simpa [second] using congrArg (f * ·) h)
  · rintro (rfl | rfl) a
    · exact f.injective.ne ((by decide : ∀ i : Lane, finRotate 3 i ≠ i) a)
    · exact f.injective.ne ((by decide : ∀ i : Lane, (finRotate 3)⁻¹ i ≠ i) a)

theorem extract {f : Fin (m+1) → Local} {p : Perm (Vertex m)} (allowed : Cover f p) :
    ∃ g : Fin (m+1) → Local, p = lift g ∧ ∀ i, g i = first (f i) ∨ g i = second (f i) := by
  have evidence (i) (a : Lane) := of_decide_eq_true (allowed (i,a))
  let g (i : Fin (m+1)) : Local :=
    let h : Function.Injective (fun a : Lane => (p (i,a)).2) := fun a b eq =>
      congrArg Prod.snd (p.injective (Prod.ext ((evidence i a).1.trans (evidence i b).1.symm) eq))
    Equiv.ofBijective _ ⟨h, Finite.surjective_of_injective h⟩
  refine ⟨g, Equiv.ext (fun ⟨i,a⟩ => Prod.ext (evidence i a).1 rfl), fun i => ?_⟩
  exact (alternatives (f i) (g i)).1 (fun a => (evidence i a).2)

theorem lift_cover (f g : Fin (m+1) → Local) (valid : ∀i, g i = first (f i) ∨ g i = second (f i)) :
    Cover f (lift g) := fun ⟨i,a⟩ => decide_eq_true ⟨rfl, (alternatives _ _).2 (valid i) a⟩

/-- Flip the matching at just the zero layer when `change` is true. -/
def choices (f : Fin (m+1) → Local) (change : Bool) (i : Fin (m+1)) :=
  if change && decide (i = 0) then second (f i) else first (f i)

theorem valid_choices (f : Fin (m+1) → Local) (b : Bool) (i : Fin (m+1)) :
    choices f b i = first (f i) ∨ choices f b i = second (f i) := by unfold choices; split <;> simp

private theorem sign_sequence {ι : Type*} (u v : ι → Local) (same : ∀i, sign (u i) = sign (v i))
    (indices : List ι) : sign (runList (indices.map u)) = sign (runList (indices.map v)) := by
  induction indices with
  | nil => rfl
  | cons i tail ih => simp only [List.map_cons, runList, Equiv.Perm.sign_mul, ih, same]

theorem same_sign (f g : Fin (m+1) → Local) (valid : ∀i, g i = first (f i) ∨ g i = second (f i)) :
    sign (lap g) = sign (lap f) := by
  rw [lap_list, lap_list, List.ofFn_eq_map, List.ofFn_eq_map]
  apply sign_sequence
  intro i
  rcases valid i with h | h <;> rw [h] <;>
    simp [first, second, show sign (finRotate 3) = 1 by decide +kernel]

theorem different (f : Fin (m+1) → Local) : lap (choices f false) ≠ lap (choices f true) := by
  rw [lap_list, lap_list, List.ofFn_succ, List.ofFn_succ]
  have tail : (fun i : Fin m => choices f true i.succ) = fun i => choices f false i.succ := by
    funext i; simp [choices, Fin.succ_ne_zero]
  rw [tail]
  simp only [runList, choices, Bool.false_and, Bool.true_and, decide_true, Bool.false_eq_true,
    ↓reduceIte, first, second, ne_eq, mul_right_inj]
  decide

/-- Two possible output covers. A failed test rejects the file in this family. -/
def select (f : Fin (m+1) → Local) : Option Bool :=
  if movesAll (lap (choices f false)) then some false
  else if movesAll (lap (choices f true)) then some true else none

theorem select_sound (f : Fin (m+1) → Local) {b} (hit : select f = some b) :
    Cover f (lift (choices f b)) ∧ (lift (choices f b)).IsCycleOn Set.univ := by
  refine ⟨lift_cover f _ (valid_choices f b), (tour_iff _).2 ((moves_iff _).1 ?_)⟩
  unfold select at hit
  split at hit
  · cases hit; assumption
  · split at hit <;> cases hit; assumption

theorem tour_iff_sign (f : Fin (m+1) → Local) : Tour f ↔ sign (lap f) = 1 := by
  constructor
  · rintro ⟨p,allowed,single⟩
    obtain ⟨g,rfl,valid⟩ := extract allowed
    rw [← same_sign f g valid]
    exact ((thirds _).2.1.mp ((moves_iff _).2 ((tour_iff g).1 single))).1
  · intro even
    have even_choice (b) := (same_sign f _ (valid_choices f b)).trans even
    have offer : ∃ b, lap (choices f b) ≠ 1 := by
      by_contra! none
      exact different f ((none false).trans (none true).symm)
    obtain ⟨b,h⟩ := offer
    exact ⟨_, lift_cover f _ (valid_choices f b), (tour_iff _).2 ((moves_iff _).1
      ((thirds _).2.1.mpr ⟨even_choice b,h⟩))⟩

theorem select_iff (f : Fin (m+1) → Local) : (select f).isSome = true ↔ Tour f := by
  constructor
  · intro yes
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,select_sound f hit⟩
  · intro existsTour
    have even := (tour_iff_sign f).1 existsTour
    have step (b) : movesAll (lap (choices f b)) = true ↔ lap (choices f b) ≠ 1 := by
      rw [(thirds _).2.1, (same_sign f _ (valid_choices f b)).trans even]
      simp
    by_cases base : lap (choices f false) = 1
    · have alt : lap (choices f true) ≠ 1 := fun h => different f (base.trans h.symm)
      have miss : ¬ movesAll (lap (choices f false)) = true := fun h => (step false).1 h base
      simp [select, miss, (step true).2 alt]
    · simp [select, (step false).2 base]

end PhysicalPnp.TourSwitchThree
