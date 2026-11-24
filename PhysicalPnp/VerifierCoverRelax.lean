import PhysicalPnp.VerifierCoverRelaxNetwork
import PhysicalPnp.SignedCutFlowCover

/-! An executable minimum half-integral vertex cover under Boolean pins.
One integral maximum flow computes a minimum cut. The pin table and the
returned half-label vector are materialized, so later lookup uses their
numbered entries. A cut with value above 2n certifies infeasibility. -/
namespace PhysicalPnp.VerifierCoverRelax

open SignedCutFlow (read source sink terminals_ne flowWork flowBound minimum_cut)

def optimumCut (E : Edges n) (p : Pins n) :=
  SignedCutFlow.solve (indexed (records E p)) (source (n+n)) (sink (n+n))

def decoded (E : Edges n) (p : Pins n) : Half n :=
  let q := (optimumCut E p).side
  labels (selectedL p q) (selectedR p q)

private theorem cheaper (E : Edges n) (p : Pins n) (u : Half n) (h : Feasible E p u) :
    (optimumCut E p).value≤cost u := by
  let G := indexed (records E p)
  have cert := (SignedCutFlow.solve_spec G _ _ (terminals_ne (n+n))).1
  have cmp := minimum_cut G _ _ (terminals_ne (n+n)) (sideOf u)
    (SignedCutFlow.extend_source _) (SignedCutFlow.extend_sink _)
  exact (cert.tight.symm.le.trans cmp).trans_eq (embed_cost E p u h)

private theorem decode_small (E : Edges n) (p : Pins n) (small : (optimumCut E p).value≤2*n) :
    Feasible E p (decoded E p) ∧ cost (decoded E p)=(optimumCut E p).value := by
  let out := optimumCut E p
  have cert := (SignedCutFlow.solve_spec (indexed (records E p)) _ _ (terminals_ne (n+n))).1
  have value := (network_cost E p out.side cert.source cert.sink).symm.trans cert.tight
  let bad := misses E (selectedL p out.side) (selectedR p out.side)
  change cost (decoded E p)+heavy n*bad=(optimumCut E p).value at value
  have zero : bad=0 := by
    by_contra h
    have large := Nat.le_mul_of_pos_right (heavy n) (Nat.pos_of_ne_zero h)
    unfold heavy at value large
    omega
  exact ⟨feasible_labels E p _ _ zero (selected_pins _ _ cert.source cert.sink),
    by simpa only [zero,Nat.mul_zero,Nat.add_zero] using value⟩

structure Report (n : ℕ) where
  assignment : Option (Vector (Fin 3) n)
  flowOps : ℕ
  emitted : ℕ

private def reportAt (E : Edges n) (pinAt : Pins n) : Report n :=
  let arcs := records E pinAt
  let out := SignedCutFlow.solve (indexed arcs) (source (n+n)) (sink (n+n))
  let solution := if out.value≤2*n then
    some (Vector.ofFn (labels (selectedL pinAt out.side) (selectedR pinAt out.side))) else none
  ⟨solution,flowWork out,arcs.length⟩

def report (E : Edges n) (p : Pins n) : Report n := reportAt E (read (Vector.ofFn p))

def solve (E : Edges n) (p : Pins n) : Option (Half n) :=
  (report E p).assignment.map (fun v=>read v)

private theorem snapshot (p : Pins n) : read (Vector.ofFn p)=p :=
  funext (SignedCutFlow.read_ofFn p)

private theorem report_at (E : Edges n) (p : Pins n) : report E p=reportAt E p :=
  congrArg (reportAt E) (snapshot p)

theorem report_assignment (E : Edges n) (p : Pins n) : (report E p).assignment =
    if (optimumCut E p).value≤2*n then some (Vector.ofFn (decoded E p)) else none := by
  rw [report_at]
  rfl

theorem solve_eq (E : Edges n) (p : Pins n) : solve E p =
    if (optimumCut E p).value≤2*n then some (decoded E p) else none := by
  rw [solve,report_assignment]
  split
  · change some (read (Vector.ofFn (decoded E p)))=some (decoded E p)
    exact congrArg some (funext (SignedCutFlow.read_ofFn _))
  · rfl

private theorem chosen (E : Edges n) (p : Pins n) (u : Half n) (h : solve E p=some u) :
    (optimumCut E p).value≤2*n ∧ decoded E p=u := by
  rw [solve_eq] at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · contradiction

theorem solve_feasible (E : Edges n) (p : Pins n) (u : Half n) (h : solve E p=some u) :
    Feasible E p u := by
  obtain ⟨small,rfl⟩:=chosen E p u h
  exact (decode_small E p small).1

theorem solve_minimal (E : Edges n) (p : Pins n) (u : Half n) (h : solve E p=some u)
    (v : Half n) (hv : Feasible E p v) : cost u≤cost v := by
  obtain ⟨small,rfl⟩:=chosen E p u h
  exact (decode_small E p small).2.le.trans (cheaper E p v hv)

theorem solve_isSome_iff (E : Edges n) (p : Pins n) :
    (solve E p).isSome=true ↔ ∃u,Feasible E p u := by
  constructor
  · intro hit
    obtain ⟨u,hu⟩:=Option.isSome_iff_exists.mp hit
    exact ⟨u,solve_feasible E p u hu⟩
  · rintro ⟨u,ok⟩
    have small := (cheaper E p u ok).trans (cost_ceiling u)
    simp [solve_eq,small]

theorem solve_none_iff (E : Edges n) (p : Pins n) :
    solve E p=none ↔ ¬∃u,Feasible E p u := by
  rw [←solve_isSome_iff]
  cases solve E p <;> simp

/-- The actual checked flow counters, number of unit arcs written, pin
table entries read from the caller and possible half-label vector writes.
These count numbered operations; they do not price the internals of a
caller-supplied pin function or describe a single-head tape clock. -/
def Report.work (r : Report n) : ℕ :=
  r.flowOps+r.emitted+n+if r.assignment.isSome then n else 0

def workBound (n m : ℕ) : ℕ :=
  let a := arcCount n m
  flowBound (n+n+2) a+a+n+n

theorem emitted_eq (E : Edges n) (p : Pins n) : (report E p).emitted=arcCount n E.length := by
  rw [report_at]
  exact record_count E p

theorem flow_budget (E : Edges n) (p : Pins n) :
    (report E p).flowOps≤flowBound (n+n+2) (arcCount n E.length) := by
  rw [report_at,←record_count E p]
  exact SignedCutFlow.flow_work_bound _ _ _ (terminals_ne _)

theorem work_bound (E : Edges n) (p : Pins n) : (report E p).work≤workBound n E.length := by
  have h := flow_budget E p
  dsimp only [Report.work,workBound]
  rw [emitted_eq]
  split <;> omega

end PhysicalPnp.VerifierCoverRelax
