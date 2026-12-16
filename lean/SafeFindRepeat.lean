import SafeFindRoute

namespace SafeFind.Stacks
open Bound

/-- The count is a unary word. It migrates from the input to scratch
one bit per pair of transitions, with one final stop marker. -/
def countUp := Cmd.spin .data (.put .left true)

theorem count_done (n : ℕ) (z l r : Bits) :
    Runs countUp (digits n++false::z,l,r) (z,digits n++l,r) (2*n+1) := by
  induction n generalizing l with
  | zero => exact stop .data _ (z,l,r)
  | succ n ih =>
    rw [digits_succ]
    have u : digits n++true::l=true::digits n++l := by
      have a : digits n++[true]=digits (n+1) := by simp [digits,List.range_succ]
      rw [←List.singleton_append,←List.append_assoc,a,digits_succ]
    have h := ih (true::l)
    rw [u] at h
    exact (more (i:=.data) (record .left true (digits n++false::z,l,r)) h).slow (by omega)

def keepCount := Cmd.seq (.put .left false) countUp

theorem keepCount_ok (n : ℕ) (z l r : Bits) :
    Runs keepCount (serialize n++z,l,r) (z,serialize n++l,r) (2*n+3) := by
  simp only [put_num,List.append_assoc,List.singleton_append]
  exact ((record .left false _).thenDo (count_done _ _ _ _)).slow (by omega)

variable {A B : Type} [Wire A] [Wire B]

theorem times_done {code : Cmd} {f : B → B} {p : Bound} {n limit : ℕ}
    (each : ∀ x : B, Works code (serialize x) (serialize (f x)) (p.eval (wt x)))
    (x : B) (small : ∀ j, j≤n → wt (f^[j] x) ≤ limit)
    (z l r : Bits) :
    Runs (.spin .left code) (serialize x++z,serialize n++l,r)
      (serialize (f^[n] x)++z,l,r) (n*(p.eval limit+1)+1) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_mul]
    exact stop .left _ (serialize x++z,l,r)
  | succ n ih =>
    have b := p.mono (small 0 (Nat.zero_le _))
    have first := (each x z (serialize n++l) r).slow b
    have later := ih (f x) (fun j hj => small (j+1) (Nat.succ_le_succ hj))
    have all := more first later
    rw [put_num,digits_succ]
    exact all.slow (by rw [Nat.succ_mul]; omega)

namespace Has

theorem iterate {n : A → ℕ} {s : A → B} {f : B → B}
    (count : Has n) (start : Has s) (step : Has f)
    (lim : ∃ p : Bound, ∀ a j, j≤n a → wt (f^[j] (s a)) ≤ p.eval (wt a)) :
    Has (fun a => f^[n a] (s a)) := by
  obtain ⟨p,small⟩ := lim
  obtain ⟨q,cap⟩ := count.bounded
  obtain ⟨prep,t,init⟩ := count.pair start
  obtain ⟨body,d,h⟩ := step
  refine ⟨.seq (.seq prep keepCount) (.spin .left body),t+2*q+q*(d.subst p+1)+6,?_⟩
  intro a z l r
  have begin := init a z l r
  simp only [put_pair,List.append_assoc] at begin
  have last := times_done h (s a) (small a) z l r
  apply ((begin.thenDo (keepCount_ok _ _ _ _)).thenDo last).slow
  simp only [add_eval,mul_eval,eval_subst]
  have upper : n a ≤ q.eval (wt a) := cap a
  have := Nat.mul_le_mul_right (d.eval (p.eval (wt a))+1) upper
  change _ ≤ t.eval (wt a)+2*q.eval (wt a)+q.eval (wt a)*(d.eval (p.eval (wt a))+1)+6
  omega

def stepFn (f : A × ℕ × B → B) (x : A × ℕ × B) := (x.1,x.2.1+1,f x)
def origin (s : A → B) (a : A) := (a,0,s a)

omit [Wire A] [Wire B] in
theorem states (f : A × ℕ × B → B) (s : A → B) (a : A) (n : ℕ) :
    (stepFn f)^[n] (origin s a)=(a,n,advance s f a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_apply,ih]
    rfl

theorem succ : Has (fun i : ℕ => i+1) := by
  refine ⟨.put .data true,1,?_⟩
  intro n z l r
  rw [put_num,put_num,digits_succ]
  exact record .data true _

theorem loop {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B}
    (count : Has n) (start : Has s) (step : Has f) (allow : Fits n s f) :
    Has (fun a => advance s f a (n a)) := by
  have init : Has (origin s) := same.pair (lit.pair start)
  have go : Has (stepFn f) := left.pair (((right.seq left).seq succ).pair step)
  obtain ⟨q,h⟩ := count.bounded
  obtain ⟨p,b⟩ := allow
  have size : ∀ a j, j≤n a → wt ((stepFn f)^[j] (origin s a)) ≤ (arg+q+p).eval (wt a) := by
    intro a j hj
    simp only [states,wt_pair,wt_num,add_eval,arg_eval]
    have ne : n a ≤ q.eval (wt a) := h a
    have := b a j hj
    omega
  refine (((iterate count init go ⟨_,size⟩).seq right).seq right).ext ?_
  intro a
  rw [states]

#print axioms loop
end Has
end SafeFind.Stacks
