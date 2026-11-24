import PhysicalPnp.TapeSweep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Crossing sequences for the repository's two-sided, single-head machine.
An entry records just the arriving control. Simulations on the two sides
may take different numbers of steps. The proof splices actual tape updates.
The crossing-sequence method goes back to F. C. Hennie (1965). -/
namespace PhysicalPnp.FixedSearch.Crossing

open TapeSweep (run_add)

/-- The boundary lies between squares k-1 and k. -/
def side (k i : ℤ) : Bool := decide (k≤i)

private def entrance (k : ℤ) (right : Bool) := if right then k else k-1

/-- Emission occurs only when a native machine step crosses the cut. -/
def record (M : Machine) (k : ℤ) (c : M.Config) : ℕ → List (Control M.extraStates)
  | 0 => []
  | t+1 =>
    let next := M.step c
    let rest := record M k next t
    if side k c.pos=side k next.pos then rest else next.control::rest

private theorem run_step (M : Machine) (c : M.Config) (t : ℕ) : M.run c (t+1)=M.run (M.step c) t := by
  simpa only [Nat.add_comm 1 t,Machine.run] using run_add M c 1 t

private theorem distance (M : Machine) (c : M.Config) :
    c.pos-1≤(M.step c).pos ∧ (M.step c).pos≤c.pos+1 := by
  exact M.head_range c 1

private theorem arrives (M : Machine) (c : M.Config) (k : ℤ)
    (crossed : side k c.pos≠side k (M.step c).pos) : (M.step c).pos=entrance k (side k (M.step c).pos) := by
  have h := distance M c
  by_cases a : k≤c.pos <;> by_cases b : k≤(M.step c).pos <;>
    simp [side,a,b,entrance] at crossed ⊢ <;> omega

/-- Use the first donor's head and its tape on side s, and the second
input tape on the opposite side. -/
def splice (M : Machine) (k : ℤ) (s : Bool) (a b : M.Config) : M.Config :=
  ⟨a.pos,a.control,fun i => if side k i=s then a.tape i else b.tape i⟩

private theorem step_splice (M : Machine) (k : ℤ) (s : Bool) (a b : M.Config) (here : side k a.pos=s) :
    M.step (splice M k s a b)=splice M k s (M.step a) b := by
  simp only [Machine.step,splice,here,if_true,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases eq : i=a.pos
  · subst i; simp [here]
  · simp [Function.update_of_ne eq]

/-- Every step in this segment originates on s. Its final destination can
be the first square across the boundary. -/
private inductive Walk (M : Machine) (k : ℤ) (s : Bool) : M.Config → ℕ → M.Config → Prop where
  | stop (a) : Walk M k s a 0 a
  | step {a b t} (here : side k a.pos=s) (rest : Walk M k s (M.step a) t b) : Walk M k s a (t+1) b

private theorem Walk.play {M k s a u t} (w : Walk M k s a t u) (b : M.Config) :
    M.run (splice M k s a b) t=splice M k s u b := by
  induction w with
  | stop => rfl
  | step here _ ih => rw [run_step,step_splice _ _ _ _ _ here,ih]

private theorem Walk.unchanged {M k s a u t} (w : Walk M k s a t u) (i : ℤ) (other : side k i≠s) :
    u.tape i=a.tape i := by
  induction w with
  | stop => rfl
  | @step a _ _ here _ ih =>
    have ne : i≠a.pos := fun eq => other (eq ▸ here)
    exact ih.trans (Function.update_of_ne ne ..)

private inductive Episodes (M : Machine) (k : ℤ) : Bool → M.Config → List (Control M.extraStates) → Bool → Prop where
  | done {s a u t ans} (walk : Walk M k s a t u) (halt : u.control=.halt ans) : Episodes M k s a [] ans
  | cross {s a u t ts ans tag} (walk : Walk M k s a t u) (pos : u.pos=entrance k (!s))
      (ctrl : u.control=tag) (rest : Episodes M k (!s) u ts ans) : Episodes M k s a (tag::ts) ans

private theorem prepend {M k s c ts ans} (h : Episodes M k s (M.step c) ts ans) (here : side k c.pos=s) :
    Episodes M k s c ts ans := by
  cases h with
  | done w fin => exact .done (.step here w) fin
  | cross w pos ctrl rest => exact .cross (.step here w) pos ctrl rest

private theorem realized (M : Machine) (k : ℤ) (t : ℕ) (c : M.Config) (ans : Bool)
    (halt : (M.run c t).control=.halt ans) : Episodes M k (side k c.pos) c (record M k c t) ans := by
  induction t generalizing c with
  | zero => exact .done (.stop c) halt
  | succ t ih =>
    rw [run_step] at halt
    have later := ih (M.step c) halt
    by_cases eq : side k c.pos=side k (M.step c).pos
    · rw [record,if_pos eq,eq]
      exact prepend later eq
    · have flip : (!side k c.pos)=side k (M.step c).pos := by
        cases a : side k c.pos <;> cases b : side k (M.step c).pos <;> simp_all
      rw [record,if_neg eq]
      exact .cross (.step rfl (.stop _)) (flip ▸ arrives M c k eq) rfl (flip ▸ later)

private theorem combine (M : Machine) (k : ℤ) (ts : List (Control M.extraStates)) (s ans : Bool) (a b : M.Config)
    (localRun : Episodes M k s a ts ans) (otherRun : Episodes M k s b ts ans) :
    ∃ t,(M.run (splice M k s a b) t).control=.halt ans := by
  induction ts generalizing s a b with
  | nil =>
    cases localRun with
    | done w halt => exact ⟨_,by rw [w.play]; exact halt⟩
  | cons q ts ih =>
    cases localRun with
    | @cross _ _ u t _ _ _ localWalk lu cu localRest =>
      cases otherRun with
      | @cross _ _ v _ _ _ _ otherWalk rv cv otherRest =>
        have swapped : splice M k s u b=splice M k (!s) v u := by
          have pos := lu.trans rv.symm
          simp only [splice,Machine.Config.mk.injEq]
          refine ⟨pos,cu.trans cv.symm,funext (fun i => ?_)⟩
          by_cases h : side k i=s
          · cases s <;> simp_all
          · have off := otherWalk.unchanged i h
            cases s <;> cases hside : side k i <;> simp_all
        obtain ⟨z,hit⟩ := ih (!s) v u otherRest localRest
        exact ⟨t+z,by rw [run_add,localWalk.play,swapped]; exact hit⟩

/-- Equal arriving-control lists splice two actual halting runs with the
same verdict. The new halting time is free to change. -/
theorem splice_halts (M : Machine) (k : ℤ) (a b : M.Config) (u v : ℕ) (ans : Bool)
    (start : side k a.pos=side k b.pos) (ha : (M.run a u).control=.halt ans)
    (hb : (M.run b v).control=.halt ans) (agree : record M k a u=record M k b v) :
    ∃ t,(M.run (splice M k (side k a.pos) a b) t).control=.halt ans := by
  apply combine M k _ _ ans a b (realized M k u a ans ha)
  rw [start,agree]
  exact realized M k v b ans hb

private theorem only_cut (M : Machine) (c : M.Config) (k : ℤ)
    (cross : side k c.pos≠side k (M.step c).pos) : k=max c.pos (M.step c).pos := by
  have h := distance M c
  by_cases a : k≤c.pos <;> by_cases b : k≤(M.step c).pos <;> simp [side,a,b] at cross <;> omega

/-- A unit-speed tick can pay for at most one cut, even if an arbitrary
finite set of candidate boundaries is supplied. -/
theorem total_crossings (M : Machine) (cuts : Finset ℤ) (c : M.Config) (t : ℕ) :
    ∑ k ∈ cuts,(record M k c t).length ≤ t := by
  induction t generalizing c with
  | zero => simp [record]
  | succ t ih =>
    let next := M.step c
    let delta := fun k => if side k c.pos=side k next.pos then 0 else 1
    have len (k : ℤ) : (record M k c (t+1)).length=(record M k next t).length+delta k := by
      by_cases eq : side k c.pos=side k next.pos
      · rw [record,if_pos eq,show delta k=0 from if_pos eq,Nat.add_zero]
      · rw [record,if_neg eq,show delta k=1 from if_neg eq,List.length_cons]
    have unit : ∑ k ∈ cuts,delta k ≤ 1 := calc
      _ ≤ ∑ k ∈ cuts,if k=max c.pos next.pos then 1 else 0 := by
        gcongr with k
        by_cases eq : side k c.pos=side k next.pos
        · simp [delta,eq]
        · rw [show delta k=1 from if_neg eq,if_pos (show k=max c.pos next.pos from only_cut M c k eq)]
      _ ≤ 1 := by simp; split <;> decide
    simp only [len,Finset.sum_add_distrib]
    exact Nat.add_le_add (ih next) unit

end PhysicalPnp.FixedSearch.Crossing
