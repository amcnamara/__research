import PhysicalPnp.ThermalDecision

/-! Search for an accepted word using one-bit tests of exact length and prefix.
The trace counts only the questions issued on the branch actually taken. -/

namespace PhysicalPnp.WordExtensionSearch

structure Query where
  size : ℕ
  pre : Word
  deriving DecidableEq, Repr

def Hit (P : Word → Prop) (q : Query) : Prop :=
  ∃ tail : Word, (q.pre ++ tail).length = q.size ∧ P (q.pre ++ tail)

def Valid (w : ℕ) (q : Query) : Prop := q.pre.length ≤ q.size ∧ q.size ≤ w

def Accurate (P : Word → Prop) (w : ℕ) (ask : Query → Bool) : Prop :=
  ∀ q, Valid w q → (ask q = true ↔ Hit P q)

structure Run where
  result : Option Word
  trace : List Query
  deriving DecidableEq, Repr

private def record (q : Query) (run : Run) : Run := ⟨run.result, q :: run.trace⟩

/-- Extend a known feasible prefix, spending one reply on each additional bit. -/
def fill (ask : Query → Bool) (k : ℕ) : ℕ → Word → Run
  | 0, p => ⟨some p, []⟩
  | r+1, p =>
    let q := ⟨k, p ++ [false]⟩
    record q (fill ask k r (p ++ [!(ask q)]))

/-- Try lengths in descending order. The first feasible length pays for exactly
that many bit queries. An empty feasible word and no feasible word are distinct. -/
def seek (ask : Query → Bool) : ℕ → Run
  | 0 =>
    let q := ⟨0, []⟩
    ⟨if ask q then some [] else none, [q]⟩
  | w+1 =>
    let q := ⟨w+1, []⟩
    record q (if ask q then fill ask (w+1) (w+1) [] else seek ask w)

theorem fill_cost (ask : Query → Bool) (k r : ℕ) (p : Word) :
    (fill ask k r p).trace.length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp [fill, record, ih]

theorem seek_cost (ask : Query → Bool) (w : ℕ) : (seek ask w).trace.length = w+1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    cases b : ask ⟨w+1, []⟩ <;> simp [seek, record, b, fill_cost, ih]

private theorem fill_valid (ask : Query → Bool) {k r w : ℕ} {p : Word}
    (space : p.length + r = k) (bound : k ≤ w) :
    ∀ q ∈ (fill ask k r p).trace, Valid w q := by
  induction r generalizing p with
  | zero => simp [fill]
  | succ r ih =>
    intro q h
    simp only [fill, record, List.mem_cons] at h
    rcases h with rfl | later
    · exact ⟨by simp; omega, bound⟩
    · exact ih (by simp; omega) q later

theorem seek_valid (ask : Query → Bool) (w : ℕ) :
    ∀ q ∈ (seek ask w).trace, Valid w q := by
  induction w with
  | zero => simp [seek, Valid]
  | succ w ih =>
    intro q h
    simp only [seek, record, List.mem_cons] at h
    rcases h with rfl | later
    · exact ⟨Nat.zero_le _, le_rfl⟩
    · split at later
      · exact fill_valid ask (by simp) le_rfl q later
      · obtain ⟨a,b⟩ := ih q later
        exact ⟨a, b.trans (Nat.le_succ _)⟩

theorem hit_empty (P : Word → Prop) (k : ℕ) :
    Hit P ⟨k, []⟩ ↔ ∃ z, z.length = k ∧ P z := by simp [Hit]

theorem hit_full {P : Word → Prop} {k : ℕ} {p : Word} (size : p.length = k) :
    Hit P ⟨k, p⟩ ↔ P p := by
  constructor
  · rintro ⟨tail, h, ok⟩
    have len : p.length + tail.length = k := by simpa using h
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [nil] using ok
  · exact fun yes => ⟨[], by simpa, by simpa⟩

theorem hit_split {P : Word → Prop} {k : ℕ} {p : Word} (room : p.length < k) :
    Hit P ⟨k, p⟩ ↔ Hit P ⟨k, p ++ [false]⟩ ∨ Hit P ⟨k, p ++ [true]⟩ := by
  constructor
  · rintro ⟨tail, size, yes⟩
    cases tail with
    | nil => simp at size; omega
    | cons b tail =>
      cases b
      · exact Or.inl ⟨tail, by simpa using size, by simpa using yes⟩
      · exact Or.inr ⟨tail, by simpa using size, by simpa using yes⟩
  · rintro (⟨tail, size, yes⟩ | ⟨tail, size, yes⟩)
    · exact ⟨false :: tail, by simpa using size, by simpa using yes⟩
    · exact ⟨true :: tail, by simpa using size, by simpa using yes⟩

theorem fill_correct {P : Word → Prop} {ask : Query → Bool} {w k r : ℕ} {p : Word}
    (answers : Accurate P w ask) (bound : k ≤ w) (space : p.length + r = k)
    (hit : Hit P ⟨k, p⟩) :
    ∃ z, (fill ask k r p).result = some z ∧ z.length = k ∧ P z := by
  induction r generalizing p with
  | zero =>
    exact ⟨p, rfl, by simpa using space, (hit_full (by simpa using space)).mp hit⟩
  | succ r ih =>
    have room : p.length < k := by omega
    have legal : Valid w ⟨k, p ++ [false]⟩ := ⟨by simp; omega, bound⟩
    have next : Hit P ⟨k, p ++ [!(ask ⟨k, p ++ [false]⟩)]⟩ := by
      cases b : ask ⟨k, p ++ [false]⟩ with
      | true => exact (answers _ legal).mp b
      | false =>
        exact ((hit_split room).mp hit).resolve_left (fun yes => by
          have := (answers _ legal).mpr yes
          simp [b] at this)
    exact ih (by simp; omega) next

/-- A returned word is accepted and has maximal length among bounded solutions. -/
def Spec (P : Word → Prop) (w : ℕ) : Option Word → Prop
  | none => ∀ z, z.length ≤ w → ¬ P z
  | some z => P z ∧ z.length ≤ w ∧ ∀ y, y.length ≤ w → P y → y.length ≤ z.length

theorem seek_correct {P : Word → Prop} {ask : Query → Bool} (w : ℕ)
    (answers : Accurate P w ask) : Spec P w (seek ask w).result := by
  induction w with
  | zero =>
    have legal : Valid 0 ⟨0, []⟩ := ⟨le_rfl, le_rfl⟩
    cases b : ask ⟨0, []⟩ with
    | true =>
      have yes := (hit_full rfl).mp ((answers _ legal).mp b)
      simpa [seek, b, Spec] using yes
    | false =>
      simp only [seek, b, Bool.false_eq_true, if_false, Spec]
      intro z len ok
      have := (answers _ legal).mpr ((hit_empty P 0).mpr ⟨z, by omega, ok⟩)
      simp [b] at this
  | succ w ih =>
    have legal : Valid (w+1) ⟨w+1, []⟩ := ⟨Nat.zero_le _, le_rfl⟩
    cases b : ask ⟨w+1, []⟩ with
    | true =>
      obtain ⟨z, out, len, yes⟩ :=
        fill_correct (r := w+1) answers le_rfl (by simp) ((answers _ legal).mp b)
      simp only [seek, b, if_true, record, out, Spec, len]
      exact ⟨yes, le_rfl, fun _ hy _ => hy⟩
    | false =>
      have smaller : Accurate P w ask := fun q h => answers q ⟨h.1, h.2.trans (Nat.le_succ _)⟩
      have old := ih smaller
      have shrink (z : Word) (hz : z.length ≤ w+1) (ok : P z) : z.length ≤ w := by
        by_cases short : z.length ≤ w
        · exact short
        · have exactSize := Nat.le_antisymm hz (Nat.succ_le_of_lt (Nat.lt_of_not_ge short))
          have impossible := (answers _ legal).mpr ((hit_empty P (w+1)).mpr ⟨z, exactSize, ok⟩)
          simp [b] at impossible
      simp only [seek, b, Bool.false_eq_true, if_false, record]
      cases outcome : (seek ask w).result with
      | none =>
        rw [outcome] at old
        exact fun z hz ok => old z (shrink z hz ok) ok
      | some z =>
        rw [outcome] at old
        exact ⟨old.1, old.2.1.trans (Nat.le_succ _), fun y hy ok => old.2.2 y (shrink y hy ok) ok⟩

private theorem fill_stable (ideal actual : Query → Bool) (k r : ℕ) (p : Word)
    (agree : ∀ q ∈ (fill ideal k r p).trace, actual q = ideal q) :
    fill actual k r p = fill ideal k r p := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    let q : Query := ⟨k,p ++ [false]⟩
    have first : actual q = ideal q := agree q List.mem_cons_self
    change record q (fill actual k r (p ++ [!(actual q)])) =
      record q (fill ideal k r (p ++ [!(ideal q)]))
    rw [first]
    exact congrArg (record q) (ih _ (fun t ht => agree t (List.mem_cons_of_mem _ ht)))

/-- Only the ideal run's actual questions need agreement, including when the
other detector could behave arbitrarily on unreached branches. -/
theorem seek_stable (ideal actual : Query → Bool) (w : ℕ)
    (agree : ∀ q ∈ (seek ideal w).trace, actual q = ideal q) : seek actual w = seek ideal w := by
  induction w with
  | zero => simp [seek, agree ⟨0,[]⟩ List.mem_cons_self]
  | succ w ih =>
    let q : Query := ⟨w+1,[]⟩
    have first : actual q = ideal q := agree q List.mem_cons_self
    simp only [seek, show actual ⟨w+1,[]⟩ = ideal ⟨w+1,[]⟩ from first]
    cases b : ideal q with
    | false =>
      have no : ideal ⟨w+1,[]⟩ = false := b
      simp only [no, Bool.false_eq_true, if_false]
      apply congrArg (record q)
      exact ih (fun t ht => agree t (by simp [seek, record, no, ht]))
    | true =>
      have yes : ideal ⟨w+1,[]⟩ = true := b
      simp only [yes, if_true]
      apply congrArg (record q)
      exact fill_stable _ _ _ _ _ (fun t ht => agree t (by simp [seek, record, yes, ht]))

/-- Any protocol that can distinguish the empty family and every singleton family
of bounded words needs at least this many bits in a padded binary transcript.
Queries can depend on preceding bits. The fixed decoder sees only that transcript. -/
theorem reply_lower_bound {w q : ℕ}
    (transcript : Option (Thermal.Certificate w) → (Fin q → Bool))
    (recover : (Fin q → Bool) → Option (Thermal.Certificate w))
    (correct : ∀ target, recover (transcript target) = target) : w+1 ≤ q := by
  have cap := Fintype.card_le_of_injective transcript (Function.LeftInverse.injective correct)
  rw [Fintype.card_option, Thermal.certificate_count, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

end PhysicalPnp.WordExtensionSearch
