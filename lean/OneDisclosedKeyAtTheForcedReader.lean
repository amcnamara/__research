import Std

/-!
One unknown key. Between equality calls, deterministic work and access to
all fixed data are arbitrary. A proposed answer is found using a known
key or the all-negative lookup. Only the first abstention can require an
external correction word. Its private part need never leave the helper.
-/

namespace OneDisclosure

inductive Check (K : Type) where
  | done (b : Bool)
  | test (v : K) (no yes : Check K)

variable {K Q W : Type} [DecidableEq K]

def Check.run (o : Option K) : Check K → Bool
  | .done b => b
  | .test v no yes => if o = some v then yes.run o else no.run o

/-- The parameter k occurs in the procedure only in an equality test. -/
def Check.detect (k : K) : Check K → Option K
  | .done _ => none
  | .test v no _ => if k = v then some v else no.detect k

theorem Check.replay (k : K) (c : Check K) :
    c.detect k = some k ∨
      (c.detect k = none ∧ c.run none = c.run (some k)) := by
  induction c with
  | done => exact .inr ⟨rfl,rfl⟩
  | test v a b ih _ =>
    by_cases h : k = v
    · exact .inl (by simp [detect,h])
    simpa [detect,run,h] using ih

structure Public (Q K W : Type) [DecidableEq K] where
  check : Q → W → Check K
  bit : Q → W → Bool
  search : Option K → Q → Option W
  correct : ∀ o q w, search o q = some w → (check q w).run o = true
  empty : ∀ o q, search o q = none → ∀ w, (check q w).run o = false

namespace Public
variable (P : Public Q K W)

/-- Acquire the key locally before answering, if a candidate from the
empty reference has a positive equality probe. -/
def before (k : K) (s : Option K) (x : Q) : Option K :=
  match s with
  | some v => some v
  | none => match P.search none x with
    | none => none
    | some y => (P.check x y).detect k

def proposal (k : K) (s : Option K) (x : Q) : Option W := P.search (P.before k s x) x

def reply (k : K) (s : Option K) (m : Bool) (x : Q) : Bool :=
  match P.proposal k s x with
  | some y => P.bit x y
  | none => m

/-- The feedback costs a key only on abstention. -/
def after (k : K) (s : Option K) (x : Q) (y : W) : Option K :=
  match P.proposal k s x with
  | some _ => P.before k s x
  | none => (P.check x y).detect k

def honest (k : K) (x : Q) (y : W) := (P.check x y).run (some k) = true

def forced (k : K) (x : Q) (y : W) :=
  ∀ z, P.honest k x z → P.bit x z = P.bit x y

def covers (k : K) (m : Bool) (s : Option K) : List (Q × W) → Prop
  | [] => True
  | (x,y) :: tail =>
    P.reply k s m x = P.bit x y ∧ covers k m (P.after k s x y) tail

def payments (k : K) (s : Option K) : List (Q × W) → Nat
  | [] => 0
  | (x,y) :: tail =>
    (if (P.proposal k s x).isSome then 0 else 1) + payments k (P.after k s x y) tail

theorem known (k : K) (x : Q) (y : W) (a : P.honest k x y) :
    ∃ z, P.search (some k) x = some z ∧ P.honest k x z := by
  cases h : P.search (some k) x with
  | some z => exact ⟨z,rfl,P.correct _ _ _ h⟩
  | none =>
    unfold honest at a
    rw [P.empty _ _ h] at a
    contradiction

/-- Without the key, a live query has exactly the two useful cases.
On the left a verified word suffices. On the right every correction
must reveal the same key, even if the verifier asks negative questions. -/
theorem cold (k : K) (x : Q) (y : W) (a : P.honest k x y) :
    (∃ z, P.proposal k none x = some z ∧ P.honest k x z ∧
      (P.after k none x y = some k ∨ P.after k none x y = none)) ∨
    (P.proposal k none x = none ∧ P.after k none x y = some k) := by
  cases h : P.search none x with
  | none =>
    have diff : (P.check x y).detect k = some k := by
      rcases (P.check x y).replay k with e | ⟨_,e⟩
      · exact e
      rw [P.empty _ _ h, show (P.check x y).run (some k) = true from a] at e
      contradiction
    exact .inr (by simp [proposal,before,after,h,diff])
  | some w =>
    apply Or.inl
    rcases (P.check x w).replay k with hit | ⟨no,eq⟩
    · obtain ⟨z,e,hz⟩ := P.known k x y a
      exact ⟨z,by simp [proposal,before,h,hit,e],hz,
        .inl (by simp [after,proposal,before,h,hit,e])⟩
    · exact ⟨w,by simp [proposal,before,h,no],eq.symm.trans (P.correct _ _ _ h),
        .inr (by simp [after,proposal,before,h,no])⟩

theorem warm (k : K) (m : Bool) (h : List (Q × W))
    (live : ∀ p ∈ h, P.honest k p.1 p.2)
    (unique : ∀ p ∈ h, P.forced k p.1 p.2) :
    P.covers k m (some k) h ∧ P.payments k (some k) h = 0 := by
  induction h with
  | nil => exact ⟨trivial,rfl⟩
  | cons p t ih =>
    rcases p with ⟨x,y⟩
    obtain ⟨z,e,hz⟩ := P.known k x y (live _ (List.mem_cons_self ..))
    have out : P.bit x z = P.bit x y := unique _ (List.mem_cons_self ..) z hz
    have rest := ih (fun p m => live p (List.mem_cons_of_mem _ m))
      (fun p m => unique p (List.mem_cons_of_mem _ m))
    simpa [covers,reply,payments,after,proposal,before,e,out] using rest

/-- One initial mode suffices for the whole transcript. No assumption
on how the queries are generated, apart from liveness and forcing. -/
theorem two_modes (k : K) (h : List (Q × W))
    (live : ∀ p ∈ h, P.honest k p.1 p.2)
    (unique : ∀ p ∈ h, P.forced k p.1 p.2) :
    (∃ m, P.covers k m none h) ∧ P.payments k none h ≤ 1 := by
  induction h with
  | nil => exact ⟨⟨false,trivial⟩,Nat.zero_le _⟩
  | cons p t ih =>
    rcases p with ⟨x,y⟩
    have l : ∀ p ∈ t, P.honest k p.1 p.2 :=
      fun p m => live p (List.mem_cons_of_mem _ m)
    have u : ∀ p ∈ t, P.forced k p.1 p.2 :=
      fun p m => unique p (List.mem_cons_of_mem _ m)
    rcases P.cold k x y (live _ (List.mem_cons_self ..)) with ⟨z,e,hz,a⟩ | ⟨e,a⟩
    · have out : P.bit x z = P.bit x y := unique _ (List.mem_cons_self ..) z hz
      rcases a with a | a
      · obtain ⟨c,b⟩ := P.warm k false t l u
        exact ⟨⟨false,by simp [covers,reply,e,out,a,c]⟩,by simp [payments,e,a,b]⟩
      · obtain ⟨⟨m,c⟩,b⟩ := ih l u
        exact ⟨⟨m,by simp [covers,reply,e,out,a,c]⟩,by simpa [payments,e,a] using b⟩
    · obtain ⟨c,b⟩ := P.warm k (P.bit x y) t l u
      exact ⟨⟨P.bit x y,by simp [covers,reply,e,a,c]⟩,by simp [payments,e,a,b]⟩

end Public
end OneDisclosure

#print axioms OneDisclosure.Check.replay
#print axioms OneDisclosure.Public.cold
#print axioms OneDisclosure.Public.two_modes
