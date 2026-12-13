import Std.Tactic

/- Equality of the report at a pair of peaks follows from a noncheap
   price-preserving meet. Only high entries are represented by some w. -/
namespace HallFivePeakEntries

variable {W J : Type}

/-- At most one exceptional corner among two rows and three columns. -/
theorem five (g : Bool → J → Option W) (a b : J) (ab : a ≠ b)
    (three : ∀ x y : J, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y)
    (A B : W)
    (ha : ∀ i, g i a = some A) (hb : ∀ i, g i b = some B)
    (meet : ∀ j k, j ≠ k → ∃ i, g i j = g i k) :
    A = B ∧ ∀ i j i' j', g i j ≠ some A → g i' j' ≠ some A → i = i' ∧ j = j' := by
  obtain ⟨r, hr⟩ := meet a b ab
  have eq := Option.some.inj ((ha r).symm.trans (hr.trans (hb r)))
  subst B
  refine ⟨rfl, ?_⟩
  intro i j l k hj hk
  have ja : j ≠ a := fun h => hj (h.symm ▸ ha i)
  have jb : j ≠ b := fun h => hj (h.symm ▸ hb i)
  have ka : k ≠ a := fun h => hk (h.symm ▸ ha l)
  have kb : k ≠ b := fun h => hk (h.symm ▸ hb l)
  have jk := three j k ja jb ka kb
  subst k
  obtain ⟨s, hs⟩ := meet j a ja
  have good : g s j = some A := hs.trans (ha s)
  have si : s ≠ i := by rintro rfl; exact hj good
  have sl : s ≠ l := by rintro rfl; exact hk good
  exact ⟨by cases s <;> cases i <;> cases l <;> simp_all, rfl⟩

/-- Two row-pairs sharing a row cannot have different common reports.
    This passes the two-by-three conclusion to three rows. -/
theorem glue {I : Type} (g : I → J → Option W)
    (r : I) (a b c : J) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u v : W)
    (h : ∀ x y, g r x ≠ some u → g r y ≠ some u → x = y)
    (k : ∀ x y, g r x ≠ some v → g r y ≠ some v → x = y) :
    u = v := by
  apply Classical.byContradiction
  intro ne
  have other (x : J) (e : g r x = some u) : g r x ≠ some v :=
    fun f => ne (Option.some.inj (e.symm.trans f))
  by_cases ha : g r a = some u
  · have hb : g r b ≠ some u := fun e => ab (k a b (other a ha) (other b e))
    have hc : g r c ≠ some u := fun e => ac (k a c (other a ha) (other c e))
    exact bc (h b c hb hc)
  · have hb : g r b = some u := by
      apply Classical.byContradiction
      intro e
      exact ab (h a b ha e)
    have hc : g r c = some u := by
      apply Classical.byContradiction
      intro e
      exact ac (h a c ha e)
    exact bc (k b c (other b hb) (other c hc))

#print axioms five
#print axioms glue
end HallFivePeakEntries
