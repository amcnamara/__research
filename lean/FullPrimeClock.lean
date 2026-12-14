import Std

/- The index type consists of tapes. Each output value is a whole list.
   The two outputs use one tape and its partner respectively. -/
namespace FullPrimeClock

variable {I A B : Type}

theorem count_involution [DecidableEq I] (p : I → I)
    (hp : ∀ t, p (p t) = t) (a : I) (ts : List I) :
    (ts.map p).count a = ts.count (p a) := by
  induction ts with
  | nil => simp
  | cons b ts ih =>
    rw [List.map_cons]
    by_cases h : b = p a
    · subst b
      rw [hp, List.count_cons_self, List.count_cons_self, ih]
    · have h' : p b ≠ a := by
        intro e
        apply h
        rw [← e, hp]
      rw [List.count_cons_of_ne h', List.count_cons_of_ne h, ih]

/-- A tail tape trades a whole right list with an index that works on
either arm alone. Other complete-cycle tapes are left fixed. -/
theorem swap [DecidableEq I] (ts : List I) (once : ∀ i, ts.count i = 1)
    (p : I → I) (hp : ∀ i, p (p i) = i)
    (left : I → A) (right : I → B) (tail : I → Prop) (covers : A → B → Prop)
    (ordinary : ∀ i, ¬ tail i → covers (left i) (right i))
    (donor : ∀ i, tail i →
      (∀ b, covers (left (p i)) b) ∧ (∀ a, covers a (right (p i))))
    (moved : ∀ i, p i ≠ i → tail i ∨ tail (p i)) :
    (ts.map fun i => (left i, right (p i))).map Prod.fst = ts.map left ∧
    ((ts.map fun i => (left i, right (p i))).map Prod.snd).Perm (ts.map right) ∧
    ∀ i, covers (left i) (right (p i)) := by
  have h : (ts.map p).Perm ts := by
    apply List.perm_iff_count.mpr
    intro a
    rw [count_involution p hp, once, once]
  refine ⟨by rw [List.map_map]; rfl, ?_, ?_⟩
  · have e := h.map right
    rw [List.map_map] at e ⊢
    exact e
  · intro i
    by_cases t : tail i
    · exact (donor i t).2 _
    by_cases fixed : p i = i
    · rw [fixed]
      exact ordinary i t
    have d := (donor (p i) ((moved i fixed).resolve_left t)).1 (right (p i))
    rw [hp] at d
    exact d

/-- The fastest source digits are unchanged by the involution, so
they can be observed together with the entire moved list. -/
theorem withContext [DecidableEq I] (ts : List I) (once : ∀ i, ts.count i = 1)
    (p : I → I) (hp : ∀ i, p (p i) = i)
    (source : I → A) (hs : ∀ i, source (p i) = source i) (right : I → B) :
    (ts.map fun i => (source i, right (p i))).Perm
      (ts.map fun i => (source i, right i)) := by
  have h : (ts.map p).Perm ts := by
    apply List.perm_iff_count.mpr
    intro a
    rw [count_involution p hp, once, once]
  have e := h.map (fun i => (source i, right i))
  simpa only [List.map_map, Function.comp_def, hs] using e

#print axioms withContext
#print axioms count_involution
#print axioms swap

end FullPrimeClock
