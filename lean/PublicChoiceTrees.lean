import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
An unrolled public choice computation after caching replies.
A positive proof of feasibility for one trial licenses its single child.
Without a proof, a rejection certificate must cover both replies.
Only the analysis, never the certificate checker, knows which trials are dead.
-/

namespace PublicChoiceTrees

variable {X : Type*}

inductive Tree (X : Type*) where
  | halt (b : Bool)
  | ask (x : X) (l r : Tree X)

def run (R : X → Bool) : Tree X → Bool
  | .halt b => b
  | .ask x l r => if R x then run R r else run R l

def absent (x : X) : Tree X → Prop
  | .halt _ => True
  | .ask y l r => y ≠ x ∧ absent x l ∧ absent x r

def fresh : Tree X → Prop
  | .halt _ => True
  | .ask x l r => absent x l ∧ absent x r ∧ fresh l ∧ fresh r

def legal (E : X → Bool → Prop) (x : X) (b : Bool) : Prop :=
  (∃ y, E x y) → E x b

def robust (E : X → Bool → Prop) (T : Tree X) (a : Bool) : Prop :=
  ∀ R, (∀ x, legal E x (R x)) → run R T = a

inductive Proof (E : X → Bool → Prop) : Tree X → ℕ → Prop where
  | stop : Proof E (.halt false) 1
  | left {x l r m} : E x false → Proof E l m → Proof E (.ask x l r) m
  | right {x l r m} : E x true → Proof E r m → Proof E (.ask x l r) m
  | both {x l r m n} : Proof E l m → Proof E r n → Proof E (.ask x l r) (m+n)

inductive Profile where
  | tip
  | fork (l r : Profile)

def leaves : Profile → ℕ
  | .tip => 1
  | .fork l r => leaves l + leaves r

/-- Choose one possible child if there is one. Split only at a fresh dead query. -/
inductive Select (E : X → Bool → Prop) : Tree X → Profile → Prop where
  | stop {b} : Select E (.halt b) .tip
  | left {x l r s} : E x false → Select E l s → Select E (.ask x l r) s
  | right {x l r s} : E x true → Select E r s → Select E (.ask x l r) s
  | both {x l r s t} : (¬∃ y, E x y) → Select E l s → Select E r t →
      Select E (.ask x l r) (.fork s t)

variable {E : X → Bool → Prop} {x : X} {l r T : Tree X} {a b : Bool}

theorem unaffected [DecidableEq X] (R : X → Bool) (h : absent x T) :
    run (Function.update R x b) T = run R T := by
  induction T with
  | halt => rfl
  | ask y u v hl hr =>
    obtain ⟨ne,hu,hv⟩ := h
    simp [run, Function.update_of_ne ne, hl hu, hr hv]

theorem next (f : fresh (.ask x l r)) (h : robust E (.ask x l r) a)
    (ok : legal E x b) : robust E (if b then r else l) a := by
  classical
  intro R good
  have hx := h (Function.update R x b) (by
    intro y
    by_cases t : y = x
    · subst y
      rw [Function.update_self]
      exact ok
    · simpa [Function.update_of_ne t] using good y)
  obtain ⟨u,v,_,_⟩ := f
  cases b <;> simpa [run, unaffected R u, unaffected R v] using hx

theorem at_halt (h : robust E (.halt b) a) : b = a := by
  classical
  apply h (fun y => if E y true then true else false)
  rintro y ⟨z, hz⟩
  split
  · assumption
  · cases z <;> tauto

theorem sound {m} (p : Proof E T m) (f : fresh T) (h : robust E T true) : False := by
  induction p with
  | stop => cases at_halt h
  | left ok _ ih => exact ih f.2.2.1 (next f h (b := false) (fun _ => ok))
  | right ok _ ih => exact ih f.2.2.2 (next f h (b := true) (fun _ => ok))
  | @both x l r _ _ _ _ ih ig =>
    by_cases ok : E x true
    · exact ig f.2.2.2 (next f h (b := true) (fun _ => ok))
    · apply ih f.2.2.1
      apply next f h (b := false)
      rintro ⟨b,hb⟩
      cases b <;> tauto

theorem complete {s} (plan : Select E T s) (f : fresh T) (h : robust E T false) :
    Proof E T (leaves s) := by
  induction plan with
  | stop =>
    rw [at_halt h]
    exact .stop
  | left ok _ ih => exact .left ok (ih f.2.2.1 (next f h (b := false) (fun _ => ok)))
  | right ok _ ih => exact .right ok (ih f.2.2.2 (next f h (b := true) (fun _ => ok)))
  | both none _ _ ih ig =>
    exact .both (ih f.2.2.1 (next f h (b := false) (fun w => (none w).elim)))
      (ig f.2.2.2 (next f h (b := true) (fun w => (none w).elim)))

/-- An unnecessary split at a live question can be pruned, with no knowledge
of a test for deadness assumed by the public verifier. -/
theorem prune {m} (p : Proof E T m) : ∃ s, Select E T s ∧ leaves s ≤ m := by
  induction p with
  | stop => exact ⟨.tip, .stop, le_rfl⟩
  | left ok _ ih =>
    obtain ⟨s,hs,ls⟩ := ih
    exact ⟨s,.left ok hs,ls⟩
  | right ok _ ih =>
    obtain ⟨s,hs,ls⟩ := ih
    exact ⟨s,.right ok hs,ls⟩
  | @both x l r m n _ _ ih ig =>
    obtain ⟨s,hs,ls⟩ := ih
    obtain ⟨t,ht,lt⟩ := ig
    by_cases some : ∃ y, E x y
    · obtain ⟨y,hy⟩ := some
      cases y
      · exact ⟨s,.left hy hs,ls.trans (Nat.le_add_right _ _)⟩
      · exact ⟨t,.right hy ht,lt.trans (Nat.le_add_left _ _)⟩
    · exact ⟨.fork s t,.both some hs ht,Nat.add_le_add ls lt⟩

/-- Average a^D with one fresh fair bit for each split. -/
def moment (v : ℚ) : Profile → ℚ
  | .tip => 1
  | .fork l r => v * (moment v l + moment v r) / 2

theorem critical (s : Profile) : moment 2 s = (leaves s : ℚ) := by
  induction s with
  | tip => simp [leaves, moment]
  | fork l r ih ig =>
    simp only [moment, leaves, ih, ig, Nat.cast_add]
    ring

theorem exact_budget (f : fresh T) (h : robust E T false) (k : ℕ) :
    (∃ m ≤ k, Proof E T m) ↔ (∃ s, Select E T s ∧ moment 2 s ≤ (k : ℚ)) := by
  constructor
  · rintro ⟨m,le,p⟩
    obtain ⟨s,plan,bound⟩ := prune p
    refine ⟨s,plan,?_⟩
    rw [critical]
    exact Nat.cast_le.mpr (bound.trans le)
  · rintro ⟨s,plan,bound⟩
    rw [critical] at bound
    exact ⟨leaves s,Nat.cast_le.mp bound,complete plan f h⟩

def full : ℕ → Profile
  | 0 => .tip
  | n+1 => .fork (full n) (full n)

def guard (s : Profile) : ℕ → Profile
  | 0 => s
  | m+1 => .fork (guard s m) .tip

theorem full_moment (v : ℚ) (n : ℕ) : moment v (full n) = v^n := by
  induction n with
  | zero => simp [full, moment]
  | succ n ih =>
    rw [full,moment,ih,pow_succ]
    ring

theorem guard_critical (m n : ℕ) :
    moment 2 (guard (full n) m) = 2^n + (m : ℚ) := by
  induction m with
  | zero => simp [guard, full_moment]
  | succ m ih =>
    rw [guard,moment,ih,moment,Nat.cast_succ]
    ring

theorem guard_lower_base (m n : ℕ) :
    moment (3/2) (guard (full n) m) = 3+(3/4)^m*((3/2)^n-3) := by
  induction m with
  | zero => simp [guard, full_moment]
  | succ m ih =>
    rw [guard,moment,ih,moment,pow_succ (3/4 : ℚ)]
    ring

theorem guard_cheap (n : ℕ) : moment (3/2) (guard (full n) (2*n)) ≤ 4 := by
  rw [guard_lower_base, pow_mul]
  have unit : ((3/4 : ℚ)^2 * (3/2))^n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have pos : 0 ≤ ((3/4 : ℚ)^2)^n := by positivity
  rw [mul_pow] at unit
  linarith

/-- Dropping the no-repeat hypothesis admits a spurious certificate. -/
theorem repeat_control :
    ∃ T : Tree Unit, robust (fun _ _ => True) T true ∧
      Proof (fun _ _ => True) T 1 ∧ ¬ fresh T := by
  refine ⟨.ask () (.halt true) (.ask () (.halt false) (.halt true)), ?_,
    .right trivial (.left trivial .stop), ?_⟩
  · intro R _
    cases h : R () <;> simp [run,h]
  · simp [fresh,absent]

#print axioms sound
#print axioms complete
#print axioms prune
#print axioms exact_budget
#print axioms guard_critical
#print axioms guard_cheap
#print axioms repeat_control

end PublicChoiceTrees
