import PhysicalPnp.Locality

/-! A finite message is emitted once at the midpoint. It moves left
one site every two ticks, accumulating mismatches as it goes. All
equations below refer to synchronous radius-one updates. -/
namespace PhysicalPnp.FixedMirror

inductive Pulse where
  | empty | arm | prepare | launch | wait (found : Bool) | sample (found : Bool)
  deriving DecidableEq, Fintype, Repr

def receive (trigger : Bool) (mid right : Pulse) (different : Bool) : Pulse :=
  if trigger then .arm else
    match mid with
    | .arm => .prepare
    | .prepare => .launch
    | .wait b => .sample b
    | _ => match right with
      | .launch => .wait false
      | .sample b => .wait (b || different)
      | _ => .empty

def spot (j : ℤ) (v : Pulse) (i : ℤ) := if i=j then v else .empty

def motion : Pulse → ℤ
  | .launch | .sample _ => -1
  | _ => 0

def advance (q : Pulse) (b : Bool) : Pulse :=
  match q with
  | .empty => .empty | .arm => .prepare | .prepare => .launch | .launch => .wait false
  | .wait a => .sample a | .sample a => .wait (a || b)

theorem move_spot (q : Pulse) (j i : ℤ) (f : ℤ→Bool) :
    receive false (spot j q i) (spot j q (i+1)) (f (i+1)) =
      spot (j+motion q) (advance q (f j)) i := by
  by_cases same : i=j
  · subst i
    cases q <;> simp [receive,spot,motion,advance]
  · by_cases next : i+1=j
    · have here : i=j+(-1) := by omega
      cases q <;> simp [receive,spot,motion,advance,same,next,here]
    · have far : i≠j+(-1) := by omega
      cases q <;> simp [receive,spot,motion,advance,same,next,far]

/-- The unique emission also fixes every later packet position and content. -/
structure Run (m : ℕ) (diff : ℕ→ℤ→Bool) (pulse : ℕ→ℤ→Pulse) : Prop where
  initial : ∀ i, pulse 0 i = .empty
  tick : ∀ t i, pulse (t+1) i =
    receive (decide (t=m ∧ i=(m:ℤ))) (pulse t i) (pulse t (i+1)) (diff t (i+1))

theorem Run.before {diff pulse} (run : Run m diff pulse) {t : ℕ} (h : t≤m) :
    ∀ i, pulse t i = .empty := by
  induction t with
  | zero => exact run.initial
  | succ t ih =>
    intro i
    rw [run.tick,ih (by omega),ih (by omega)]
    simp [show t≠m by omega,receive]

theorem Run.emitted {diff pulse} (run : Run m diff pulse) :
    pulse (m+1) = spot m .arm := by
  funext i
  rw [run.tick,run.before le_rfl,run.before le_rfl]
  by_cases same : i=(m:ℤ) <;> simp [receive,spot,same]

theorem Run.move {diff pulse} (run : Run m diff pulse) {t : ℕ} (late : m<t) {j : ℤ} {q : Pulse}
    (atTime : pulse t = spot j q) : pulse (t+1) = spot (j+motion q) (advance q (diff t j)) := by
  funext i
  rw [run.tick,atTime]
  simpa only [show t≠m by omega,false_and,decide_false] using move_spot q j i (diff t)

theorem Run.first {diff pulse} (run : Run m diff pulse) : pulse (m+5) = spot ((m:ℤ)-1) (.sample false) := by
  have a := run.move (by omega) run.emitted
  have b := run.move (by omega) a
  have c := run.move (by omega) b
  have d := run.move (by omega) c
  simpa only [advance,motion,Int.add_zero] using d

theorem Run.two_ticks {diff pulse} (run : Run m diff pulse) {t : ℕ} (late : m<t) {j : ℤ} {b : Bool}
    (atTime : pulse t = spot j (.sample b)) :
    pulse (t+2) = spot (j-1) (.sample (b || diff t j)) := by
  have a := run.move late atTime
  have b := run.move (by omega) a
  simpa only [advance,motion,Int.add_zero] using b

def visited (m : ℕ) (hit : ℕ→Bool) : ℕ→Bool
  | 0 => false
  | s+1 => visited m hit s || hit (m-1-s)

private theorem visited_iff (m : ℕ) (hit : ℕ→Bool) (s : ℕ) (within : s ≤ m) :
    visited m hit s = true ↔ ∃ j, m-s ≤ j ∧ j<m ∧ hit j = true := by
  induction s with
  | zero => simp [visited]; omega
  | succ s ih =>
    rw [visited,Bool.or_eq_true,ih (by omega)]
    constructor
    · rintro (⟨j,lo,hi,h⟩|h)
      · exact ⟨j,by omega,hi,h⟩
      · exact ⟨m-1-s,by omega,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩
      by_cases old : m-s ≤ j
      · exact Or.inl ⟨j,old,hi,h⟩
      · exact Or.inr ((show j=m-1-s by omega) ▸ h)

theorem Run.samples {diff pulse} (run : Run m diff pulse) (hit : ℕ→Bool)
    (paired : ∀ j<m, diff (3*m+3-2*j) j = hit j) (s : ℕ) (within : s<m) :
    pulse (m+5+2*s) = spot ((m:ℤ)-1-s) (.sample (visited m hit s)) := by
  induction s with
  | zero => simpa [visited] using run.first
  | succ s ih =>
    have more := run.two_ticks (t:=m+5+2*s) (by omega) (ih (by omega))
    have signal := paired (m-1-s) (by omega)
    rw [show 3*m+3-2*(m-1-s)=m+5+2*s by omega,
      show ((m-1-s:ℕ):ℤ)=(m:ℤ)-1-s by omega] at signal
    rw [signal] at more
    simpa only [visited,show m+5+2*(s+1)=m+5+2*s+2 by omega,
      show (m:ℤ)-1-↑(s+1)=(m:ℤ)-1-s-1 by omega] using more

def report (q : Pulse) (different : Bool) := match q with
  | .sample b => b || different
  | _ => false

theorem Run.verdict {diff pulse} (run : Run m diff pulse) (pos : 0<m) (hit : ℕ→Bool)
    (paired : ∀ j<m, diff (3*m+3-2*j) j = hit j) :
    report (pulse (3*m+3) 0) (diff (3*m+3) 0) = true ↔ ∃ j<m, hit j = true := by
  have center := run.samples hit paired (m-1) (by omega)
  rw [show m+5+2*(m-1)=3*m+3 by omega,show (m:ℤ)-1-↑(m-1:ℕ)=0 by omega] at center
  have zero := paired 0 pos
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.cast_zero] at zero
  rw [center,zero]
  change (visited m hit (m-1) || hit 0)=true ↔ _
  -- Only unfold the final iteration; the accumulator's width stays m.
  have last : visited m hit m = (visited m hit (m-1) || hit 0) := by
    conv_lhs => arg 3; rw [show m=m-1+1 from (Nat.sub_add_cancel pos).symm]
    simp [visited]
  simpa only [←last,Nat.sub_self,zero_le,true_and] using visited_iff m hit m le_rfl

end PhysicalPnp.FixedMirror
