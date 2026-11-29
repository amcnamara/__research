import RobustWiring

/-! Agreement of the equivalence-class description with the printer's direct edge assignments. -/
namespace RobustLift

abbrev Seam := Nat × Nat

/-- Each nonloop destination receives one source and no source is a nonloop destination.
    A proper edge coloring has this property on fiber addresses, including repeated arcs. -/
def DirectRouting (es : List Seam) : Prop :=
  ∀ e ∈ es, e.1≠e.2 → ∀ q ∈ es, q.1≠q.2 →
    e.1≠q.2 ∧ (e.2=q.2 → e.1=q.1)

def directSource (es : List Seam) (i : Nat) :=
  ((es.find? (fun q => decide (q.1≠q.2 ∧ q.2=i))).map Prod.fst).getD i

private theorem direct_stays (es : List Seam) (i : Nat)
    (h : ∀ q ∈ es, q.1≠q.2 → q.2≠i) : directSource es i=i := by
  unfold directSource
  have noHit : es.find? (fun q => decide (q.1≠q.2 ∧ q.2=i))=none :=
    List.find?_eq_none.mpr (fun q hq hits => (h q hq (of_decide_eq_true hits).1) (of_decide_eq_true hits).2)
  rw [noHit]; rfl

private theorem direct_link (es : List Seam) (proper : DirectRouting es) (e : Seam) (he : e ∈ es)
    (different : e.1≠e.2) : directSource es e.1=e.1 ∧ directSource es e.2=e.1 := by
  refine ⟨direct_stays _ _ (fun q hq diff => (proper e he different q hq diff).1.symm),?_⟩
  unfold directSource
  cases eq : es.find? (fun q => decide (q.1≠q.2 ∧ q.2=e.2)) with
  | none => exact False.elim (List.find?_eq_none.mp eq e he (decide_eq_true ⟨different,rfl⟩))
  | some q =>
    have hq := List.mem_of_find?_eq_some eq
    have test : decide (q.1≠q.2 ∧ q.2=e.2)=true := List.find?_some (p := fun (u : Seam) => decide (u.1≠u.2 ∧ u.2=e.2)) eq
    have facts := of_decide_eq_true test
    exact (proper q hq facts.1 e he different).2 facts.2

private theorem direct_idem (es : List Seam) (proper : DirectRouting es) (i : Nat) :
    directSource es (directSource es i)=directSource es i := by
  cases eq : es.find? (fun q => decide (q.1≠q.2 ∧ q.2=i)) with
  | none => have hi : directSource es i=i := by unfold directSource; rw [eq]; rfl
            rw [hi,hi]
  | some q =>
    have hi : directSource es i=q.1 := by unfold directSource; rw [eq]; rfl
    rw [hi]
    have test : decide (q.1≠q.2 ∧ q.2=i)=true := List.find?_some (p := fun (u : Seam) => decide (u.1≠u.2 ∧ u.2=i)) eq
    exact (direct_link _ proper q (List.mem_of_find?_eq_some eq) (of_decide_eq_true test).1).1

private theorem normal_reps (es rs : List Seam) (label : Nat → Nat)
    (idem : ∀ i, label (label i)=label i)
    (orient : ∀ e ∈ es, e.1≠e.2 → label e.1=e.1 ∧ label e.2=e.1)
    (start : ∀ i, rep rs i=i ∨ rep rs i=label i) :
    ∀ i, rep (es.foldl glue rs) i=i ∨ rep (es.foldl glue rs) i=label i := by
  induction es generalizing rs with
  | nil => exact start
  | cons e es ih =>
    apply ih _ (fun q hm => orient q (by simp [hm]))
    intro i
    by_cases same : e.1=e.2
    · by_cases hit : rep rs i=rep rs e.2 <;> simpa [glue,rep,same,hit] using start i
    · obtain ⟨fixed,dest⟩ := orient e (by simp) same
      have root : rep rs e.1=e.1 := by simpa [fixed] using start e.1
      have invariant (j : Nat) : label (rep rs j) = label j := by
        rcases start j with h|h <;> rw [h]
        exact idem j
      by_cases hit : rep rs i=rep rs e.2
      · have site : label i=e.1 := (invariant i).symm.trans
          ((congrArg label hit).trans ((invariant e.2).trans dest))
        exact Or.inr (by simp [glue,rep,hit,root,site])
      · simpa [glue,rep,hit] using start i

/-- For the actual properly colored graph these are precisely the single assignment per
    sorted edge made by the Python printer. Duplicate arcs and loops have no effect. -/
theorem direct_equals_gluing (es : List Seam) (proper : DirectRouting es) (i : Nat) :
    rep (es.foldl glue []) i=directSource es i := by
  have normal := normal_reps es [] (directSource es) (direct_idem _ proper) (direct_link _ proper)
    (fun _ => Or.inl rfl)
  by_cases hit : ∃ q ∈ es, q.1≠q.2 ∧ q.2=i
  · obtain ⟨q,hq,neq,rfl⟩ := hit
    obtain ⟨fixed,dest⟩ := direct_link es proper q hq neq
    have root : rep (es.foldl glue []) q.1=q.1 := by simpa [fixed] using normal q.1
    exact (all_glued es [] q hq).symm.trans (root.trans dest.symm)
  · have stay := direct_stays es i (fun q hq neq eq => hit ⟨q,hq,neq,eq⟩)
    simpa [stay] using normal i

end RobustLift
