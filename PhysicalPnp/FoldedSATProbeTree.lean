import PhysicalPnp.UniqueProbeSharp

/-! Exact deterministic point queries to an otherwise hidden map. Query and
response spaces can be infinite; a response may be an entire real vector.
A point can distinguish at most its assigned hidden label from the baseline. -/
namespace PhysicalPnp.FoldedSAT.ProbeTree
open UniqueProbeTranscript (Tree)

variable {S X Y : Type*}

private def labels (key : X → Option S) (x : X) : Finset S := (key x).toFinset

private theorem belongs (key : X → Option S) (s : S) (x : X) :
    s ∈ labels key x ↔ key x=some s := by
  cases h : key x <;> simp [labels,h,eq_comm]

/-- For each individually accepted alternative, a point bearing that label
must be present on the rejecting baseline transcript itself. -/
theorem baseline_hit (key : X → Option S) (base : X → Y) (hidden : S → X → Y)
    (same : ∀ s x,key x≠some s → hidden s x=base x) (T : Tree X Y)
    (no : T.run base=false) (s : S) (yes : T.run (hidden s)=true) :
    ∃ p ∈ T.trace base,key p.1=some s := by
  classical
  obtain ⟨p,seen,hit⟩ := UniqueProbeTranscript.must_hit (labels key) base hidden
    (fun i x away => same i x (fun h => away ((belongs key i x).mpr h))) T s
    (by rw [no,yes]; decide)
  exact ⟨p,seen,(belongs key s p.1).mp hit⟩

theorem baseline_lower [Fintype S] (key : X → Option S) (base : X → Y) (hidden : S → X → Y)
    (same : ∀ s x,key x≠some s → hidden s x=base x) (T : Tree X Y)
    (no : T.run base=false) (yes : ∀ s,T.run (hidden s)=true) :
    Fintype.card S≤T.cost base := by
  classical
  apply UniqueProbeTranscript.exact_count (labels key) base hidden
    (fun s x away => same s x (fun h => away ((belongs key s x).mpr h))) _ T no yes
  intro x
  cases h : key x <;> simp [labels,h]

theorem total_key_lower [Fintype S] (key : X → S) (base : X → Y) (hidden : S → X → Y)
    (same : ∀ s x,key x≠s → hidden s x=base x) (T : Tree X Y)
    (no : T.run base=false) (yes : ∀ s,T.run (hidden s)=true) :
    Fintype.card S≤T.cost base :=
  baseline_lower (fun x => some (key x)) base hidden
    (fun s x away => same s x (fun hit => away (congrArg some hit))) T no yes

/-- Scan the supplied public list until an exact reply differs from the
baseline at that point. No equality test on points is used. -/
def scan [DecidableEq Y] (point : S → X) (base : X → Y) (ids : List S) : Tree X Y :=
  UniqueProbeTranscript.scan point (fun s y => decide (y≠base (point s))) ids

private theorem scan_hit [DecidableEq Y] (point : S → X) (base oracle : X → Y)
    (ids : List S) (hit : ∃ s∈ids,oracle (point s)≠base (point s)) :
    (scan point base ids).run oracle=true := by
  induction ids with
  | nil => simp at hit
  | cons s ss ih =>
    obtain ⟨i,mem,diff⟩ := hit
    by_cases h : oracle (point s)=base (point s)
    · have m : i∈ss := (List.mem_cons.mp mem).resolve_left (fun eq => diff (eq ▸ h))
      simpa [scan,UniqueProbeTranscript.scan,Tree.run,h] using ih ⟨i,m,diff⟩
    · simp [scan,UniqueProbeTranscript.scan,Tree.run,h]

/-- A separating point per label attains the lower bound. The cost cap holds
on arbitrary response functions, including histories outside the promise. -/
theorem scan_exact [Fintype S] [DecidableEq Y] (point : S → X) (base : X → Y)
    (hidden : S → X → Y) (separates : ∀ s,hidden s (point s)≠base (point s))
    (ids : List S) (full : ∀ s,s∈ids) (unique : ids.Nodup) :
    let T := scan point base ids
    T.run base=false ∧ (∀ s,T.run (hidden s)=true) ∧
      T.cost base=Fintype.card S ∧ ∀ f,T.cost f≤Fintype.card S := by
  classical
  have card : ids.length=Fintype.card S := by
    have all : ids.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun s => List.mem_toFinset.mpr (full s))
    rw [←List.toFinset_card_of_nodup unique,all,Finset.card_univ]
  have reject := UniqueProbeTranscript.scan_no point (fun s y => decide (y≠base (point s))) ids base
    (fun s => by simp)
  exact ⟨reject.1,fun s => scan_hit point base (hidden s) ids ⟨s,full s,separates s⟩,
    reject.2.trans card,fun f => (UniqueProbeTranscript.scan_cost _ _ ids f).trans card.le⟩

/-- In the mathematical exact-answer tree model every separating family
admits an optimal reader, including real-vector response spaces. The branch
test here uses classical exact equality of replies. -/
theorem attainable [Fintype S] (point : S → X) (base : X → Y) (hidden : S → X → Y)
    (separates : ∀ s,hidden s (point s)≠base (point s)) :
    ∃ T : Tree X Y,T.run base=false ∧ (∀ s,T.run (hidden s)=true) ∧
      T.cost base=Fintype.card S ∧ ∀ f,T.cost f≤Fintype.card S := by
  classical
  exact ⟨scan point base Finset.univ.toList,
    scan_exact point base hidden separates _ (fun s => by simp) (Finset.nodup_toList _)⟩

variable {Q : Type*}

/-- From each control state the reader can halt or choose a query and an
arbitrary continuation indexed by its full answer. A control state can store
the entire query history. -/
abbrev Step (Q X Y : Type*) := Q → Bool ⊕ (X × (Y → Q))

/-- A finite execution, indexed by the exact number of queries made. -/
inductive Halts (step : Step Q X Y) (oracle : X → Y) : Q → ℕ → Bool → Prop where
  | stop (q b) (done : step q = .inl b) : Halts step oracle q 0 b
  | query (q x next n b) (ask : step q = .inr (x,next))
      (rest : Halts step oracle (next (oracle x)) n b) : Halts step oracle q (n+1) b

private def truncate (step : Step Q X Y) : ℕ → Q → Tree X Y
  | 0, q => match step q with
    | .inl b => .leaf b
    | .inr _ => .leaf true
  | n+1, q => match step q with
    | .inl b => .leaf b
    | .inr (x,next) => .ask x (fun y => truncate step n (next y))

private theorem exact_halt {step : Step Q X Y} {oracle : X → Y} {q n b}
    (r : Halts step oracle q n b) :
    (truncate step n q).run oracle=b ∧ (truncate step n q).cost oracle=n := by
  induction r with
  | stop q b done => simp [truncate,done,Tree.run,Tree.cost,Tree.trace]
  | query q x next n b ask rest ih =>
    simpa [truncate,ask,Tree.run,Tree.cost,Tree.trace] using ih

private theorem accept_truncate {step : Step Q X Y} {oracle : X → Y} {q n b}
    (r : Halts step oracle q n b) (accepted : b=true) (t : ℕ) :
    (truncate step t q).run oracle=true := by
  induction r generalizing t with
  | stop q b done => cases t <;> simp [truncate,done,Tree.run,accepted]
  | query q x next n b ask rest ih =>
    cases t with
    | zero => simp [truncate,ask,Tree.run]
    | succ t => simpa [truncate,ask,Tree.run] using ih accepted t

/-- The baseline and each promised alternative may halt at different times.
The reader is allowed to run forever on every other oracle. -/
theorem finite_baseline_lower [Fintype S] (key : X → Option S) (base : X → Y)
    (hidden : S → X → Y) (same : ∀ s x,key x≠some s → hidden s x=base x)
    (step : Step Q X Y) (q : Q) (t : ℕ) (no : Halts step base q t false)
    (yes : ∀ s,∃ u,Halts step (hidden s) q u true) : Fintype.card S≤t := by
  obtain ⟨verdict,cost⟩ := exact_halt no
  rw [←cost]
  apply baseline_lower key base hidden same _ verdict
  intro s
  obtain ⟨u,accept⟩ := yes s
  exact accept_truncate accept rfl t

end PhysicalPnp.FoldedSAT.ProbeTree
