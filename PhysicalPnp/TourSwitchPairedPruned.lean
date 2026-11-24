import PhysicalPnp.TourSwitchPairedRaw

/-! A tour through an edge-deleted paired-switch board chooses one of three
settings at each block. For each setting all six required edges are read
directly from the supplied adjacency matrix. The output stores both the
selected switches and the successor of each original vertex. -/
namespace PhysicalPnp.TourSwitchPairedPruned

open TourSwitchLaneIndex (Block)
open TourSwitchPaired (Vertex Size marks straight turn graph successor)
open TourSwitchParse (Cover Matrix)
open TourSwitchRawBranch (Hamiltonian)

def flag (s : Option Bool) (l : Fin 2) : Bool := if l = 0 then decide (s = some false)
  else decide (s = some true)

def target (e : Fin n ≃ Vertex m) (u : Vertex m) (on_ : Bool) : Fin n :=
  e.symm (straight m (if on_ then turn m u else u))

theorem target_marks (e : Fin n ≃ Vertex m) (s : Block m → Option Bool) (u : Vertex m) :
    successor e (marks s) (e.symm u) = target e u (flag (s u.2.2) u.1) := by
  obtain ⟨l, a, i⟩ := u
  simp only [successor, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    TourSwitchPaired.step_site, target]
  fin_cases l <;> rfl

def blockOK (e : Fin n ≃ Vertex m) (A : Matrix n) (i : Block m) (s : Option Bool) : Bool :=
  (List.finRange 2).all fun l => (List.finRange 3).all fun a =>
    A (e.symm (l,a,i)) (target e (l,a,i) (flag s l))

theorem block_iff (e : Fin n ≃ Vertex m) (A : Matrix n) (i : Block m) (s : Option Bool) :
    blockOK e A i s = true ↔
      ∀ l a, A (e.symm (l,a,i)) (target e (l,a,i) (flag s l)) = true := by
  simp [blockOK, List.all_eq_true]

theorem cover_iff (e : Fin n ≃ Vertex m) (A : Matrix n) (s : Block m → Option Bool) :
    Cover A (successor e (marks s)) ↔ ∀ i, blockOK e A i (s i) = true := by
  constructor
  · intro cover i
    apply (block_iff ..).2
    intro l a
    simpa only [target_marks] using cover (e.symm (l,a,i))
  · intro all i
    obtain ⟨⟨l,a,j⟩, rfl⟩ := e.symm.surjective i
    rw [target_marks]
    exact (block_iff ..).1 (all j) l a

def Contained (e : Fin n ≃ Vertex m) (A : Matrix n) : Prop :=
  ∀ i j, A i j = true → TourSwitchPaired.matrix e i j = true

private theorem all_settings (e : Fin n ≃ Vertex m) (A : Matrix n) (within : Contained e A)
    (p : Equiv.Perm (Fin n)) (legal : Cover A p) (tour : p.IsCycleOn Set.univ) :
    ∃ s : Block m → Option Bool, successor e (marks s) = p := by
  have pruned : Cover (TourSwitchPaired.matrix e) p := fun i => within _ _ (legal i)
  let q : {v : Equiv.Perm (Vertex m) // TourSwitchPaired.Cover v ∧ v.IsCycleOn Set.univ} :=
    ⟨e.permCongr p, (TourSwitchPaired.transfer e p).1 pruned,
      (TourSwitchPresentation.conjugate_tour e p).2 tour⟩
  obtain ⟨s, eq⟩ := (TourSwitchPaired.tours m).surjective q
  have stepEq : TourSwitchPaired.step (marks s) = e.permCongr p := congrArg Subtype.val eq
  refine ⟨s, Equiv.ext fun i => ?_⟩
  simp [successor, Equiv.permCongr_apply, stepEq]

private theorem marks_cycle (e : Fin n ≃ Vertex m) (s : Block m → Option Bool) :
    (successor e (marks s)).IsCycleOn Set.univ := by
  apply (TourSwitchPaired.successor_cycle ..).2
  intro i hit
  have eq : s i = some false := of_decide_eq_true hit
  simp [marks, eq]

def options : List (Option Bool) := [none, some false, some true]

def pick (e : Fin n ≃ Vertex m) (A : Matrix n) (i : Block m) : Option (Option Bool) :=
  options.find? (blockOK e A i)

theorem pick_some (e : Fin n ≃ Vertex m) (A : Matrix n) (i : Block m) :
    (pick e A i).isSome = true ↔ ∃ s, blockOK e A i s = true := by
  have listed (s : Option Bool) : s ∈ options := by
    cases s with
    | none => simp [options]
    | some b => cases b <;> simp [options]
  cases h : pick e A i with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact fun s => List.find?_eq_none.mp h s (listed s)
  | some s =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨s, List.find?_some h⟩

structure Witness (n m : ℕ) where
  settings : Vector (Option Bool) (m+1)
  next : Vector (Fin n) n

def emit (e : Fin n ≃ Vertex m) (s : Vector (Option Bool) (m+1)) : Vector (Fin n) n :=
  Vector.ofFn fun i => let u := e i; target e u (flag (s.get u.2.2) u.1)

theorem emit_stores (e : Fin n ≃ Vertex m) (s : Vector (Option Bool) (m+1)) :
    TourSwitchMerge.Stores (emit e s) (successor e (marks s.get)) := by
  intro i
  simpa [emit, Vector.get] using (target_marks e s.get (e i)).symm

def picks (e : Fin n ≃ Vertex m) (A : Matrix n) : Vector (Option (Option Bool)) (m+1) :=
  Vector.ofFn (pick e A)

theorem read_pick (e : Fin n ≃ Vertex m) (A : Matrix n) (i : Block m) :
    (picks e A).get i = pick e A i := by simp [picks, Vector.get]

def select (e : Fin n ≃ Vertex m) (A : Matrix n) : Option (Witness n m) :=
  let p := picks e A
  if (List.finRange (m+1)).all (fun i => (p.get i).isSome) then
    let s := Vector.ofFn fun i => (p.get i).getD none
    some ⟨s, emit e s⟩
  else none

theorem select_iff (e : Fin n ≃ Vertex m) (A : Matrix n) :
    (select e A).isSome = true ↔ ∀ i, ∃ s, blockOK e A i s = true := by
  simp only [select]
  split <;> rename_i h
  · simpa only [Option.isSome_some, true_iff, ←pick_some, ←read_pick] using
      (show ∀ i, ((picks e A).get i).isSome = true from by simpa [List.all_eq_true] using h)
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, ←pick_some, ←read_pick]
    exact fun good => h (by simp [List.all_eq_true, good])

theorem select_sound (e : Fin n ≃ Vertex m) (A : Matrix n) (w : Witness n m)
    (found : select e A = some w) :
    let p := successor e (marks w.settings.get)
    TourSwitchMerge.Stores w.next p ∧ Cover A p ∧ p.IsCycleOn Set.univ := by
  dsimp only
  unfold select at found
  dsimp only at found
  split at found <;> rename_i h
  · cases found
    refine ⟨emit_stores e _, (cover_iff e A _).2 ?_, marks_cycle e _⟩
    intro i
    have yes : (pick e A i).isSome = true := by
      simpa only [←read_pick] using (List.all_eq_true.mp h i (List.mem_finRange i))
    cases eq : pick e A i with
    | none => simp [eq] at yes
    | some s =>
      simpa [picks, Vector.get, eq] using (List.find?_some (p := blockOK e A i) eq)
  · contradiction

theorem select_complete (e : Fin n ≃ Vertex m) (A : Matrix n) (within : Contained e A) :
    (select e A).isSome = true ↔ Hamiltonian A := by
  constructor
  · intro ok
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_, (select_sound e A w found).2⟩
  · rintro ⟨p, legal, tour⟩
    obtain ⟨s, rfl⟩ := all_settings e A within p legal tour
    exact (select_iff ..).2 (fun i => ⟨s i, (cover_iff ..).1 legal i⟩)

end PhysicalPnp.TourSwitchPairedPruned
