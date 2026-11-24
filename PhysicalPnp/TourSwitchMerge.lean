import PhysicalPnp.TourSwitchMergeWalk

/-! Consider each offered successor exchange once. Exchange the two
successors if they currently lie on different cycles. The final cycle
partition contains every initial cycle and both endpoints of every offer.
Consequently it contains the orbits of every alternative subselection. -/
namespace PhysicalPnp.TourSwitchMerge
open Equiv Equiv.Perm

def initial (p : Permutation n) : Table n := Vector.ofFn p
theorem initial_stores (p : Permutation n) : Stores (initial p) p := by
  intro i
  simp [initial,Vector.get]

/-- Construct one new dense table. Each cell uses at most two equality
tests, one indexed read and one write. No permutation closures accumulate. -/
def exchange (v : Table n) (e : Pair n) : Table n :=
  Vector.ofFn (fun i=>if i=e.1 then v.get e.2 else if i=e.2 then v.get e.1 else v.get i)

theorem exchange_stores (v : Table n) (p : Permutation n) (stored : Stores v p) (e : Pair n) :
    Stores (exchange v e) (switch p e) := by
  intro i
  change (Vector.ofFn _).get i=_
  have read (f : Fin n→Fin n) : (Vector.ofFn f).get i=f i := by simp [Vector.get]
  rw [read]
  by_cases a : i=e.1
  · rw [if_pos a,a]
    simpa only [switch,mul_apply,Equiv.swap_apply_left] using stored e.2
  · by_cases b : i=e.2
    · rw [if_neg a,if_pos b,b]
      simpa only [switch,mul_apply,Equiv.swap_apply_right] using stored e.1
    · rw [if_neg a,if_neg b]
      simpa only [switch,mul_apply,Equiv.swap_apply_of_ne_of_ne a b] using stored i

structure Run (n : ℕ) where
  table : Table n
  chosen : List (Pair n)
  work : ℕ

def merge (v : Table n) : List (Pair n)→Run n
  | []=>⟨v,[],1⟩
  | e::es=>
    let test:=walk v e.2 n e.1
    if test.value then
      let rest:=merge v es
      ⟨rest.table,rest.chosen,test.work+rest.work+2⟩
    else
      let rest:=merge (exchange v e) es
      ⟨rest.table,e::rest.chosen,test.work+rest.work+4*n+5⟩

structure Summary (p : Permutation n) (es : List (Pair n)) (out : Run n) : Prop where
  stored : Stores out.table (applyPairs p out.chosen)
  choices : out.chosen.Sublist es
  initialCycles : Refines p (applyPairs p out.chosen)
  endpoints : ∀e∈es,(applyPairs p out.chosen).SameCycle e.1 e.2

theorem summary (v : Table n) (p : Permutation n) (h : Stores v p) (es : List (Pair n)) :
    Summary p es (merge v es) := by
  induction es generalizing v p with
  | nil=>exact ⟨h,.slnil,fun _ _ same=>same,by simp⟩
  | cons e es ih=>
    have tested:=walk_orbit v p h e.1 e.2
    cases test : (walk v e.2 n e.1).value with
    | true=>
      have info:=ih v p h
      simp only [merge,test,if_true]
      refine ⟨info.stored,info.choices.cons e,info.initialCycles,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|mem
      · exact info.initialCycles (tested.1 test)
      · exact info.endpoints f mem
    | false=>
      have diff : ¬p.SameCycle e.1 e.2 := fun yes=>Bool.false_ne_true (test.symm.trans (tested.2 yes))
      have info:=ih (exchange v e) (switch p e) (exchange_stores v p h e)
      simp only [merge,test,Bool.false_eq_true,if_false]
      refine ⟨info.stored,info.choices.cons₂ e,fun _ _ same=>info.initialCycles (switch_refines p e diff same),?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|mem
      · exact info.initialCycles (joined p _ diff)
      · exact info.endpoints f mem

private theorem kept_inside (p q : Permutation n) (es : List (Pair n)) (before : Refines p q)
    (in_q : ∀e∈es,q.SameCycle e.1 e.2) : Refines (applyPairs p es) q := by
  induction es generalizing p with
  | nil=>exact before
  | cons e es ih=>exact ih _ (switch_within p q e before (in_q _ (by simp))) (fun f hf=>in_q f (by simp [hf]))

theorem dominates (p : Permutation n) (es : List (Pair n)) (s : List (Pair n)) (sub : s.Sublist es) :
    Refines (applyPairs p s) (applyPairs p (merge (initial p) es).chosen) := by
  have info:=summary _ p (initial_stores p) es
  exact kept_inside _ _ _ info.initialCycles (fun e he=>info.endpoints e (sub.subset he))

def report (p : Permutation n) (es : List (Pair n)) : Meter (Option (List (Pair n))) :=
  let result:=merge (initial p) es
  let final:=check result.table
  ⟨if final.value then some result.chosen else none,result.work+final.work+2*n+3⟩

def solve (p : Permutation n) (es : List (Pair n)) := (report p es).value

theorem sound (p : Permutation n) (es s : List (Pair n)) (found : solve p es=some s) :
    s.Sublist es ∧ (applyPairs p s).IsCycleOn Set.univ := by
  let out:=merge (initial p) es
  have h:=summary _ p (initial_stores p) es
  change (if (check out.table).value then some out.chosen else none)=some s at found
  cases test : (check out.table).value with
  | false=>simp [test] at found
  | true=>
    have eq : out.chosen=s := by simpa [test] using found
    rw [←eq]
    exact ⟨h.choices,(check_spec _ _ h.stored).1 test⟩

theorem complete (p : Permutation n) (es : List (Pair n)) :
    (solve p es).isSome=true ↔ ∃s : List (Pair n),s.Sublist es ∧ (applyPairs p s).IsCycleOn Set.univ := by
  constructor
  · intro hit
    obtain ⟨s,h⟩:=Option.isSome_iff_exists.mp hit
    exact ⟨s,sound p es s h⟩
  · rintro ⟨s,available,cycle⟩
    let out:=merge (initial p) es
    have h:=summary _ p (initial_stores p) es
    have all_:= (tour_iff _).1 cycle
    have one : (applyPairs p out.chosen).IsCycleOn Set.univ := (tour_iff _).2 (fun a b=>dominates p es s available (all_ a b))
    have test : (check out.table).value=true := (check_spec _ _ h.stored).2 one
    simp [solve,report,show merge (initial p) es=out from rfl,test]

theorem none_iff (p : Permutation n) (es : List (Pair n)) : solve p es=none ↔
    ∀s : List (Pair n),s.Sublist es → ¬(applyPairs p s).IsCycleOn Set.univ := by
  constructor
  · intro no s available tour
    have hit:=(complete p es).2 ⟨s,available,tour⟩
    simp [no] at hit
  · intro no
    cases hit : solve p es with
    | none=>rfl
    | some s=>
      obtain ⟨available,tour⟩:=sound p es s hit
      exact (no s available tour).elim

theorem merge_work (v : Table n) (es : List (Pair n)) :
    (merge v es).work≤(6*n+6)*es.length+1 := by
  induction es generalizing v with
  | nil=>simp [merge]
  | cons e es ih=>
    have cost:=walk_work v e.1 e.2 n
    cases t : (walk v e.2 n e.1).value with
    | false=>
      have rest:=ih (exchange v e)
      simp only [merge,t,Bool.false_eq_true,if_false,List.length_cons,Nat.mul_succ]
      omega
    | true=>
      have rest:=ih v
      simp only [merge,t,if_true,List.length_cons,Nat.mul_succ]
      omega

/-- Word operations on dense numbered records. Initializing the successor
table includes n calls to the supplied p. No native-tape overhead is assumed. -/
theorem work_bound (p : Permutation n) (es : List (Pair n)) :
    (report p es).work≤(6*n+6)*es.length+(2*n+3)*n+3*n+7 := by
  have build:=merge_work (initial p) es
  have final:=check_work (merge (initial p) es).table
  change (merge (initial p) es).work+(check (merge (initial p) es).table).work+2*n+3≤_
  omega

end PhysicalPnp.TourSwitchMerge
