import SafeFindSerialize
import SafeFindCompile

/-!
Concrete time-limited deterministic rule. Start in control state 1 with
empty left stack and serialized public input on the right. State 0 halts.
A transition reads the two tops, removes them when present, and pushes
one fixed finite string per stack. The first matching transition wins.
The table is finite, even if the computation it describes would diverge.
-/
namespace SafeFind
namespace Machine

abbrev Tape := List Bool
abbrev Frame := ℕ × Tape × Tape
abbrev Table := List (Frame × Frame)

def equal (x y : Tape) : Bool :=
  (x.length == y.length) && (List.range x.length).all
    fun i => x.getD i false == y.getD i false

@[simp] theorem equal_iff (x y : Tape) : equal x y = true ↔ x = y := by
  constructor
  · intro h
    simp only [equal,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
    apply List.ext_getElem h.1
    intro i hi hj
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.getD_some] using h.2 i hi
  · rintro rfl
    simp [equal]

def sees (f k : Frame) :=
  (f.1 == k.1) && equal (f.2.1.take 1) k.2.1 && equal (f.2.2.take 1) k.2.2

def lookup (c : Table) (f : Frame) :=
  ((c.filter fun r => sees f r.1).headD ((1,[],[]),(1,[],[]))).2

def update (f u : Frame) : Frame :=
  (u.1, u.2.1 ++ f.2.1.tail, u.2.2 ++ f.2.2.tail)

def tick (c : Table) (f : Frame) := if f.1 == 0 then f else update f (lookup c f)

def load (x : Tape) : Frame := (1,[],x)
def deliver (c : Table) (z : Tape × ℕ × Frame) := tick c z.2.2

def run (c : Table) (x : Tape) := advance load (deliver c) x
def extract (f : Frame) := if f.1 == 0 then f.2.2 else []

def call (c : Table) (b : Bound) (x : Tape) :=
  extract (run c x (b.eval x.length))

theorem sticky (c : Table) (x : Tape) {t u : ℕ} (le : t ≤ u)
    (halt : (run c x t).1 = 0) : run c x u = run c x t := by
  induction u,le using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    change tick c (run c x u) = _
    rw [ih]
    simp [tick,halt]

theorem response (c : Table) (b : Bound) (x : Tape) {t : ℕ}
    (le : t ≤ b.eval x.length) (halt : (run c x t).1 = 0) :
    call c b x = (run c x t).2.2 := by
  simp [call,sticky c x le halt,extract,halt]

theorem timeout (c : Table) (b : Bound) (x : Tape)
    (late : ∀ t ≤ b.eval x.length, (run c x t).1 ≠ 0) : call c b x = [] := by
  simp [call,extract,late _ le_rfl]

theorem head_mem {X : Type} {d : X} {l : List X} (h : l ≠ []) : l.headD d ∈ l := by
  obtain ⟨x,r,rfl⟩ := List.exists_cons_of_ne_nil h
  simp

theorem lookup_weight (c : Table) (f : Frame) : wt (lookup c f) ≤ wt c + 1 := by
  unfold lookup
  by_cases h : (c.filter fun r => sees f r.1) = []
  · rw [h]
    change 1 ≤ _
    omega
  let u := ((c.filter fun r => sees f r.1).headD ((1,[],[]),(1,[],[])))
  have hu : u ∈ c := (List.mem_filter.mp (head_mem h)).1
  have bound := wt_le_of_mem hu
  change wt u.2 ≤ _
  change wt u.1 + wt u.2 + 1 ≤ _ at bound
  omega

theorem tail_weight (x : Tape) : wt x.tail ≤ wt x := by
  cases x <;> simp [wt_cons]

theorem update_weight (f u : Frame) : wt (update f u) ≤ wt f + wt u := by
  rcases f with ⟨s,l,r⟩
  rcases u with ⟨t,a,b⟩
  simp only [update,wt_pair,wt_append]
  have := tail_weight l
  have := tail_weight r
  omega

theorem tick_weight (c : Table) (f : Frame) :
    wt (tick c f) ≤ wt f + (wt c+1) := by
  unfold tick
  split
  · omega
  · exact (update_weight ..).trans (Nat.add_le_add_left (lookup_weight c f) _)

theorem run_weight (c : Table) (x : Tape) (t : ℕ) :
    wt (run c x t) ≤ 1 + wt x + t*(wt c+1) := by
  induction t with
  | zero => change 1 + (0 + wt x) ≤ _; simp
  | succ t ih =>
    change wt (tick c (run c x t)) ≤ _
    rw [Nat.succ_mul]
    have := tick_weight c (run c x t)
    omega

end Machine
end SafeFind
