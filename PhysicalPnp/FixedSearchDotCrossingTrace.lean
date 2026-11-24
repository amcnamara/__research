import PhysicalPnp.FixedSearchCrossing

/-! Splicing preserves the entire finite crossing record as well as
the halting verdict. Each segment has a fixed endpoint side, including
the final segment terminating after the last crossing. -/
namespace PhysicalPnp.FixedSearch.DotCrossing

open Crossing (record side splice)
open private Walk Walk.play Walk.unchanged run_step step_splice entrance arrives from PhysicalPnp.FixedSearchCrossing
open TapeSweep (run_add)

private theorem record_add (M : Machine) (k : ℤ) (c : M.Config) (t u : ℕ) :
    record M k c (t+u)=record M k c t++record M k (M.run c t) u := by
  induction t generalizing c with
  | zero => simp [record,Machine.run]
  | succ t ih =>
    by_cases h : side k c.pos=side k (M.step c).pos <;> simp [Nat.succ_add,record,run_step,ih,h]

private theorem quiet (M : Machine) (k : ℤ) (c : M.Config) (u : ℕ) (hit : c.control=.halt b) :
    record M k c u=[] := by
  have stopped : M.step c=c := by
    rcases c with ⟨pos,ctrl,tape⟩
    cases hit
    simp [Machine.step,Machine.action,Direction.offset]
  induction u with
  | zero => rfl
  | succ u ih => simp [record,stopped,ih]

theorem record_stable (M : Machine) (k : ℤ) (c : M.Config) {s t : ℕ} {u v : Bool}
    (first : (M.run c s).control=.halt u) (second : (M.run c t).control=.halt v) :
    record M k c s=record M k c t := by
  rcases le_total s t with st | ts
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le st
    rw [record_add,quiet _ _ _ _ first,List.append_nil]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ts
    rw [record_add,quiet _ _ _ _ second,List.append_nil]

private theorem same_segment {M k s a t c} (walk : Walk M k s a t c) (b : M.Config) :
    record M k (splice M k s a b) t=record M k a t := by
  induction walk with
  | stop => rfl
  | @step a c t here _ ih => simp only [record,step_splice _ _ _ _ _ here,ih]; rfl

private theorem end_segment {M k s a t c} (walk : Walk M k s a t c) (start : side k a.pos=s) :
    record M k a t=if side k c.pos=s then [] else [c.control] := by
  induction walk with
  | stop => simp [record,start]
  | @step a c t here more ih =>
    rw [record]
    cases more with
    | stop =>
      by_cases h : side k (M.step a).pos=s
      · simp [record,here,h]
      · simp [record,here,h,Ne.symm h]
    | step again _ =>
      rw [if_pos (here.trans again.symm)]
      exact ih again

private inductive Sections (M : Machine) (k : ℤ) : Bool → M.Config → List (Control M.extraStates) → Bool → Prop
  | done {s a c t ans} (walk : Walk M k s a t c) (halt : c.control=.halt ans) (last : side k c.pos=s) :
      Sections M k s a [] ans
  | cross {s a c t ts ans tag} (walk : Walk M k s a t c) (pos : c.pos=entrance k (!s))
      (ctrl : c.control=tag) (rest : Sections M k (!s) c ts ans) : Sections M k s a (tag::ts) ans

private theorem prepend_step {M k s c ts ans} (rest : Sections M k s (M.step c) ts ans) (here : side k c.pos=s) :
    Sections M k s c ts ans := by
  cases rest with
  | done w h e => exact .done (.step here w) h e
  | cross w p h rest => exact .cross (.step here w) p h rest

private theorem slices (M : Machine) (k : ℤ) (t : ℕ) (a : M.Config) (ans : Bool)
    (hit : (M.run a t).control=.halt ans) : Sections M k (side k a.pos) a (record M k a t) ans := by
  induction t generalizing a with
  | zero => exact .done (.stop a) hit rfl
  | succ t ih =>
    rw [run_step] at hit
    have rest := ih (M.step a) hit
    by_cases h : side k a.pos=side k (M.step a).pos
    · rw [record,if_pos h,h]
      exact prepend_step rest h
    · have flip : (!side k a.pos)=side k (M.step a).pos := by
        cases left : side k a.pos <;> cases right : side k (M.step a).pos <;> simp_all
      rw [record,if_neg h]
      exact .cross (.step rfl (.stop _)) (flip ▸ arrives M a k h) rfl (flip ▸ rest)

private theorem side_enters (k : ℤ) (s : Bool) : side k (entrance k s)=s := by
  cases s <;> simp [entrance,side]

private theorem replay (M : Machine) (k : ℤ) (ts : List (Control M.extraStates)) (s ans : Bool) (a b : M.Config)
    (ha : side k a.pos=s) (hb : side k b.pos=s) (l : Sections M k s a ts ans) (r : Sections M k s b ts ans) :
    ∃t,(M.run (splice M k s a b) t).control=.halt ans ∧ record M k (splice M k s a b) t=ts := by
  induction ts generalizing s a b with
  | nil =>
    cases l with
    | done walk halt last =>
      exact ⟨_,by rw [walk.play]; exact halt,by rw [same_segment walk,end_segment walk ha,if_pos last]⟩
  | cons tag ts ih =>
    cases l with
    | @cross _ _ u t _ _ _ west wu cu left =>
      cases r with
      | @cross _ _ v _ _ _ _ east wv cv right =>
        have su : side k u.pos= !s := wu ▸ side_enters k (!s)
        have sv : side k v.pos= !s := wv ▸ side_enters k (!s)
        have swap : splice M k s u b=splice M k (!s) v u := by
          simp only [splice,Machine.Config.mk.injEq]
          refine ⟨wu.trans wv.symm,cu.trans cv.symm,funext (fun i=>?_)⟩
          by_cases h : side k i=s
          · cases s <;> simp_all
          · have off := east.unchanged i h
            cases s <;> cases hside : side k i <;> simp_all
        obtain ⟨z,done,seen⟩ := ih (!s) v u sv su right left
        have different : side k u.pos≠s := by rw [su]; cases s <;> decide
        refine ⟨t+z,by rw [run_add,west.play,swap]; exact done,?_⟩
        rw [record_add,same_segment west,end_segment west ha,if_neg different,west.play,swap,seen,cu]
        rfl

/-- Equal donor labels yield a real mixed execution with the same label.
The two executions may pause on either side for different amounts of time. -/
theorem splice_record (M : Machine) (k : ℤ) (a b : M.Config) (u v : ℕ) (ans : Bool)
    (start : side k a.pos=side k b.pos) (ha : (M.run a u).control=.halt ans)
    (hb : (M.run b v).control=.halt ans) (same : record M k a u=record M k b v) :
    let mixed := splice M k (side k a.pos) a b
    ∃t,(M.run mixed t).control=.halt ans ∧ record M k mixed t=record M k a u := by
  apply replay M k _ _ ans a b rfl start.symm (slices M k u a ans ha)
  rw [start,same]
  exact slices M k v b ans hb

end PhysicalPnp.FixedSearch.DotCrossing
