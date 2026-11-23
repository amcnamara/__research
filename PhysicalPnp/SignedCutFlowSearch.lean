import PhysicalPnp.SignedCutFlow
import Mathlib.Data.List.FinRange

/-! Deterministic residual reachability with an explicit edge list for each
discovered vertex. A frontier scan stops at its first eligible numbered record. -/
namespace PhysicalPnp.SignedCutFlow

inductive ResidualPath (G : Digraph n m) (f : Flow m) (s : Fin n) :
    Fin n → List (Fin m) → Prop
  | start : ResidualPath G f s s []
  | step {p} (e : Fin m) : ResidualPath G f s (residualTail G f e) p → e ∉ p →
      ResidualPath G f s (residualHead G f e) (e::p)

theorem ResidualPath.value {G : Digraph n m} {f : Flow m} {s v} {p}
    (h : ResidualPath G f s v p) : PathValue G f s v p := by
  induction h with
  | start => exact path_start _ _ _
  | step e _ fresh ih => exact path_extend _ _ _ e _ fresh ih

theorem ResidualPath.length_le {G : Digraph n m} {f : Flow m} {s v} {p}
    (h : ResidualPath G f s v p) : p.length ≤ m := by
  have distinct : p.Nodup := by
    induction h with
    | start => exact .nil
    | step e _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩
  simpa using distinct.length_le_card

theorem ResidualPath.stays {G : Digraph n m} {f : Flow m} {s v} {p}
    (h : ResidualPath G f s v p) {q : Side n} (closed : Closed G f q) (hs : q s = true) :
    q v = true := by
  induction h with
  | start => exact hs
  | step e _ _ ih => exact closed e ih

/-- Return the first successful probe together with the number examined. -/
def firstProbe (accept : A → Bool) : List A → Option A × ℕ
  | [] => (none, 0)
  | a::as => if accept a then (some a, 1) else
      let next := firstProbe accept as
      (next.1, next.2 + 1)

theorem firstProbe_eq (accept : A → Bool) (as : List A) :
    (firstProbe accept as).1 = as.find? accept := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : accept a <;> simp [firstProbe, h, ih]

theorem firstProbe_le (accept : A → Bool) (as : List A) :
    (firstProbe accept as).2 ≤ as.length := by
  induction as with
  | nil => exact le_refl _
  | cons a as ih => cases h : accept a <;> simp [firstProbe, h, ih]

abbrev Table (n m : ℕ) := Vector (Option (List (Fin m))) n

def seen (D : Table n m) (v : Fin n) := (read D v).isSome

def put (D : Table n m) (v : Fin n) (p : List (Fin m)) := D.set v.val (some p)

@[simp] theorem read_put (D : Table n m) (v : Fin n) (p : List (Fin m)) (w : Fin n) :
    read (put D v p) w = if w=v then some p else read D w := by
  by_cases eq : w=v
  · subst w; simp [put, read]
  · have ne : v.val ≠ w.val := fun h => eq (Fin.ext h.symm)
    simp [put, read, eq, ne]

theorem seen_mono (D : Table n m) (v : Fin n) (p : List (Fin m)) (w : Fin n)
    (hit : seen D w = true) : seen (put D v p) w = true := by
  by_cases eq : w=v
  · simp [seen, eq]
  · simpa only [seen, read_put, if_neg eq] using hit

private theorem exists_path (D : Table n m) (v : Fin n) (hit : seen D v = true) :
    ∃ p, read D v = some p := by
  cases h : read D v with
  | none => simp [seen, h] at hit
  | some p => exact ⟨p, rfl⟩

def initialTable (s : Fin n) (m : ℕ) : Table n m := Vector.ofFn fun v => if v=s then some [] else none

structure Sound (G : Digraph n m) (f : Flow m) (s : Fin n) (D : Table n m) : Prop where
  root : seen D s = true
  record : ∀ v p, read D v = some p → ResidualPath G f s v p ∧
    ∀ e ∈ p, seen D (residualHead G f e) = true

theorem sound_initial (G : Digraph n m) (f : Flow m) (s : Fin n) :
    Sound G f s (initialTable s m) := by
  constructor
  · simp [seen, initialTable]
  · intro v p h
    by_cases eq : v=s
    · subst v
      simp [initialTable] at h
      subst p
      exact ⟨.start, by simp⟩
    · simp [initialTable, eq] at h

def eligible (G : Digraph n m) (f : Flow m) (D : Table n m) (e : Fin m) :=
  seen D (residualTail G f e) && !seen D (residualHead G f e)

def scan (G : Digraph n m) (f : Flow m) (D : Table n m) :=
  firstProbe (eligible G f D) (List.finRange m)

theorem scan_le (G : Digraph n m) (f : Flow m) (D : Table n m) : (scan G f D).2 ≤ m := by
  simpa [scan] using firstProbe_le (eligible G f D) (List.finRange m)

theorem scan_hit {G : Digraph n m} {f : Flow m} {D : Table n m} {e}
    (hit : (scan G f D).1 = some e) :
    seen D (residualTail G f e) = true ∧ seen D (residualHead G f e) = false := by
  rw [scan, firstProbe_eq] at hit
  simpa [eligible] using List.find?_some hit

theorem scan_closed {G : Digraph n m} {f : Flow m} {D : Table n m}
    (no : (scan G f D).1 = none) : Closed G f (seen D) := by
  rw [scan, firstProbe_eq, List.find?_eq_none] at no
  intro e ht
  have h := no e (List.mem_finRange e)
  simpa [eligible, ht] using h

def grow (G : Digraph n m) (f : Flow m) (D : Table n m) (e : Fin m) :=
  put D (residualHead G f e) (e :: (read D (residualTail G f e)).getD [])

theorem sound_grow {G : Digraph n m} {f : Flow m} {s} {D : Table n m} {e}
    (sound : Sound G f s D) (hit : (scan G f D).1 = some e) : Sound G f s (grow G f D e) := by
  obtain ⟨old, new⟩ := scan_hit hit
  obtain ⟨prev, saved⟩ := exists_path D _ old
  obtain ⟨path, internal⟩ := sound.record _ _ saved
  have fresh : e ∉ prev := fun mem => by simpa [new] using internal e mem
  unfold grow
  rw [saved]
  simp only [Option.getD_some]
  constructor
  · exact seen_mono _ _ _ _ sound.root
  · intro v p entry
    by_cases eq : v=residualHead G f e
    · subst v
      simp [read_put] at entry
      subst p
      refine ⟨.step e path fresh, ?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with hi|hi
      · subst i; simp [seen]
      · exact seen_mono _ _ _ _ (internal i hi)
    · rw [read_put, if_neg eq] at entry
      obtain ⟨walk, inside⟩ := sound.record _ _ entry
      exact ⟨walk, fun i hi => seen_mono _ _ _ _ (inside i hi)⟩

def missing (D : Table n m) := Finset.univ.filter (fun v => seen D v = false)

private theorem missing_put (D : Table n m) (v : Fin n) (p : List (Fin m)) :
    missing (put D v p) = (missing D).erase v := by
  ext w
  by_cases eq : w=v <;> simp [missing, seen, eq]

theorem missing_grow {G : Digraph n m} {f : Flow m} {D : Table n m} {e}
    (hit : (scan G f D).1 = some e) : (missing (grow G f D e)).card + 1 = (missing D).card := by
  rw [grow, missing_put]
  apply Finset.card_erase_add_one
  simp [missing, (scan_hit hit).2]

structure Search (n m : ℕ) where
  table : Table n m
  probes : ℕ
  inserts : ℕ

def explore (G : Digraph n m) (f : Flow m) : ℕ → Table n m → Search n m
  | 0, D => ⟨D, 0, 0⟩
  | fuel+1, D =>
    let r := scan G f D
    match r.1 with
    | none => ⟨D, r.2, 0⟩
    | some e =>
      let next := explore G f fuel (grow G f D e)
      ⟨next.table, r.2 + next.probes, next.inserts + 1⟩

theorem explore_spec (G : Digraph n m) (f : Flow m) (s : Fin n) (fuel : ℕ) (D : Table n m)
    (sound : Sound G f s D) (enough : (missing D).card ≤ fuel) :
    let out := explore G f fuel D
    Sound G f s out.table ∧ Closed G f (seen out.table) ∧ out.probes ≤ fuel*m ∧ out.inserts ≤ fuel := by
  induction fuel generalizing D with
  | zero =>
    refine ⟨sound, ?_, by simp [explore], by simp [explore]⟩
    intro e _
    have emptySet : missing D = ∅ := Finset.card_eq_zero.mp (by omega)
    cases h : seen D (residualHead G f e) with
    | true => exact h
    | false =>
      have : residualHead G f e ∈ missing D := by simp [missing, h]
      simp [emptySet] at this
  | succ fuel ih =>
    cases h : (scan G f D).1 with
    | none =>
      simp only [explore, h]
      refine ⟨sound, scan_closed h, ?_, by omega⟩
      have := scan_le G f D
      rw [Nat.succ_mul]
      omega
    | some e =>
      have drops := missing_grow h
      obtain ⟨good, closed, probes, inserts⟩ := ih (grow G f D e) (sound_grow sound h) (by omega)
      simp only [explore, h]
      refine ⟨good, closed, ?_, by omega⟩
      have := scan_le G f D
      rw [Nat.succ_mul]
      omega

def search (G : Digraph n m) (f : Flow m) (s : Fin n) := explore G f n (initialTable s m)

theorem search_spec (G : Digraph n m) (f : Flow m) (s : Fin n) :
    let out := search G f s
    Sound G f s out.table ∧ Closed G f (seen out.table) ∧ out.probes ≤ n*m ∧ out.inserts ≤ n :=
  explore_spec G f s n _ (sound_initial _ _ _) (by simpa using (missing (initialTable s m)).card_le_univ)

theorem seen_iff_path (G : Digraph n m) (f : Flow m) (s v : Fin n) :
    seen (search G f s).table v = true ↔ ∃ p, ResidualPath G f s v p := by
  obtain ⟨good, closed, _⟩ := search_spec G f s
  constructor
  · intro hv
    obtain ⟨p, h⟩ := exists_path _ _ hv
    exact ⟨p, (good.record _ _ h).1⟩
  · rintro ⟨p, h⟩
    exact h.stays closed good.root

end PhysicalPnp.SignedCutFlow
