import PhysicalPnp.AnchoredWordSuffix

/-! Execute both bit transitions from each reachable suffix and keep a
dictionary state if every rule ending at this position permits it. -/
namespace PhysicalPnp.AnchoredWord

def Clear (rules : List Ban) (time : ℕ) (q : List Bool) : Prop :=
  ∀ p ∈ rules, p.stop = time → ¬ p.pattern <:+ q

instance (rules : List Ban) (time : ℕ) (q : List Bool) : Decidable (Clear rules time q) := by
  unfold Clear
  infer_instance

theorem clear_summary (rules : List Ban) (time : ℕ) (w : List Bool) :
    Clear rules time (summary rules w) ↔ Clear rules time w := by
  constructor
  · intro ok p mem due hit
    exact ok p mem due ((suffix_summary (pattern_mem mem)).mpr hit)
  · intro ok p mem due hit
    exact ok p mem due ((suffix_summary (pattern_mem mem)).mp hit)

def images (rules : List Ban) (previous : List (List Bool)) : List (List Bool) :=
  previous.flatMap fun q => [nextState rules q false, nextState rules q true]

theorem mem_images (rules : List Ban) (previous : List (List Bool)) (q : List Bool) :
    q ∈ images rules previous ↔ ∃ u ∈ previous, ∃ b, nextState rules u b = q := by
  simp only [images, List.mem_flatMap, List.mem_cons, List.mem_singleton, Bool.exists_bool]
  simp only [List.not_mem_nil, or_false, eq_comm]

def layer (rules : List Ban) (time : ℕ) (previous : List (List Bool)) : List (List Bool) :=
  let possible := images rules previous
  (states rules).filter fun q => decide (q ∈ possible ∧ Clear rules time q)

def reachable (rules : List Ban) : ℕ → List (List Bool)
  | 0 => if Valid rules [] then [[]] else []
  | i+1 => layer rules (i+1) (reachable rules i)

theorem budget (rules : List Ban) (i : ℕ) : (reachable rules i).length ≤ (states rules).length := by
  cases i with
  | zero => simp only [reachable]; split <;> simp [states]
  | succ i => exact List.length_filter_le ..

theorem mem_reachable (rules : List Ban) (i : ℕ) (q : List Bool) :
    q ∈ reachable rules i ↔ ∃ w : List Bool, w.length = i ∧ Valid rules w ∧ summary rules w = q := by
  induction i generalizing q with
  | zero =>
    by_cases ok : Valid rules []
    · simp [reachable, ok, summary, eq_comm]
    · simp [reachable, ok]
  | succ i ih =>
    change q ∈ layer rules (i+1) (reachable rules i) ↔ _
    rw [layer, List.mem_filter]
    simp only [decide_eq_true_eq, mem_images]
    constructor
    · rintro ⟨_, ⟨u, hu, b, rfl⟩, clear⟩
      obtain ⟨w, length, valid, rfl⟩ := (ih u).mp hu
      rw [transition] at clear ⊢
      exact ⟨w ++ [b], by simp [length], (valid_append_bit ..).mpr
        ⟨valid, by simpa [length] using (clear_summary ..).mp clear⟩, rfl⟩
    · rintro ⟨w, length, valid, rfl⟩
      obtain blank | ⟨v, b, eq⟩ := List.eq_nil_or_concat w
      · simp [blank] at length
      · rw [List.concat_eq_append] at eq
        subst w
        have hv : v.length = i := by simpa using length
        obtain ⟨prev, last⟩ := (valid_append_bit ..).mp valid
        exact ⟨(summary_spec ..).1,
          ⟨_, (ih _).mpr ⟨v, hv, prev, rfl⟩, b, transition ..⟩,
          (clear_summary ..).mpr (by simpa [hv, Clear] using last)⟩

theorem decision (rules : List Ban) (n : ℕ) :
    (reachable rules n).isEmpty = false ↔ ∃ w : List Bool, w.length = n ∧ Valid rules w := by
  constructor
  · intro live
    obtain ⟨q, hq⟩ : ∃ q, q ∈ reachable rules n := by
      cases eq : reachable rules n with
      | nil => simp [eq] at live
      | cons q qs => exact ⟨q, by simp⟩
    obtain ⟨w, hw, ok, _⟩ := (mem_reachable ..).mp hq
    exact ⟨w, hw, ok⟩
  · rintro ⟨w, hw, ok⟩
    have mem := (mem_reachable rules n (summary rules w)).mpr ⟨w, hw, ok, rfl⟩
    cases eq : reachable rules n <;> simp_all

end PhysicalPnp.AnchoredWord
