import SafeFindBank

namespace SafeFind

/-- Semantics supplied to a rule, independent of the implementation and
of the choice of which distinct representatives to exhibit. -/
structure Presented (n s : ℕ) (h : History) (r : Bank) : Prop where
  edges : ∀ e, e ∈ columns r ↔ Full n h e
  distinct : (columns r).Nodup
  patterns : ∀ z ∈ r, z.2.map Prod.fst = inks
  length : ∀ z ∈ r, ∀ a ∈ z.2, a.2.length = s
  fresh : ∀ z ∈ r, ∀ a ∈ z.2, a.2.Nodup
  actual : ∀ z ∈ r, ∀ a ∈ z.2, ∀ w ∈ a.2, Trial n h z.1 a.1 w

variable {n s : ℕ} {h : History}

theorem paid (pos : 0<s) (ok : InRange n h)
    (z : Edge × Shelf) (hz : z ∈ report n s h) (a : Pattern × List Word) (ha : a ∈ z.2) :
    Full n h z.1 ∧ Sample s (Trial n h z.1 a.1) a.2 := by
  obtain ⟨f,r⟩ := (report_iff pos ok).mp hz
  rw [r] at ha
  rw [(shelf_iff ..).mp ha]
  exact ⟨f,trial_sample ok f.1 ..⟩

theorem complete_short {b : Batch} (pos : 0<s) (ok : InRange n h)
    (small : b ∈ short s (report n s h)) :
    Full n h b.1.1 ∧ ∀ w, w ∈ b.2 ↔ Trial n h b.1.1 b.1.2 w := by
  obtain ⟨z,hz,e,ha,sz⟩ := (short_iff ..).mp small
  obtain ⟨f,t⟩ := paid pos ok z hz (b.1.2,b.2) ha
  rw [← e]
  exact ⟨f,fun w => ⟨t.sound w,t.covers sz w⟩⟩

theorem report_ready (pos : 0<s) (ok : InRange n h)
    (none : short s (report n s h) = []) : Presented n s h (report n s h) := by
  refine ⟨column_iff pos ok,columns_fresh ..,?_,?_,
    fun z hz a ha => (paid pos ok z hz a ha).2.unique,
    fun z hz a ha => (paid pos ok z hz a ha).2.sound⟩
  · intro z hz
    rw [((report_iff pos ok).mp hz).2]
    simp [shelf,Function.comp_def]
  · intro z hz a ha
    have := (paid pos ok z hz a ha).2.limit
    by_contra bad
    have missed : ((z.1,a.1),a.2) ∈ short s (report n s h) :=
      (short_iff ..).mpr ⟨z,hz,rfl,ha,by dsimp; omega⟩
    simp [none] at missed

theorem Presented.multiplicity {r : Bank} (a : Presented n s h r)
    {e : Edge} (he : Full n h e) (p : Pattern) :
    ∃ l : List Word, l.length = s ∧ l.Nodup ∧ ∀ w ∈ l, Trial n h e p w := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((a.edges e).mpr he)
  have hp : p ∈ z.2.map Prod.fst := (a.patterns z hz).symm ▸ mem_inks p
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨_,a.length z hz q hq,a.fresh z hz q hq,a.actual z hz q hq⟩

#print axioms report_ready
#print axioms complete_short

end SafeFind
