import PhysicalPnp.ClauseSyndromeFiberWork
import PhysicalPnp.ClauseSyndromeIndependentCoordinates
import PhysicalPnp.ClauseSyndromeAxisWork

/-! A complete writer on arbitrary ternary sensor boards. For each compatible
set of parity labels, an ordinary flow decoder tries to place distinct cells. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber

open Independent (basis axisCells mix)

structure Trials (n : ℕ) where
  found : Option (Signal n × List Choice)
  attempts : ℕ
  indexedWork : ℕ

def place (cs : List (Cell n)) : List (Signal n) → Trials n
  | [] => ⟨none,0,0⟩
  | u :: us =>
    let trial := Axis.Work.measure cs u
    match trial.value with
    | some ks => ⟨some (u,ks),1,trial.work⟩
    | none =>
      let next := place cs us
      ⟨next.found,next.attempts+1,trial.work+next.indexedWork⟩

private theorem placed (cs : List (Cell n)) (us : List (Signal n)) (u : Signal n) (ks : List Choice)
    (ok : (place cs us).found=some (u,ks)) : u∈us ∧ reading cs ks=some u := by
  induction us with
  | nil => simp [place] at ok
  | cons v us ih =>
    cases hit : (Axis.Work.measure cs v).value with
    | none =>
      obtain ⟨mem,reads⟩ := ih (by simpa [place,hit] using ok)
      exact ⟨List.mem_cons_of_mem _ mem,reads⟩
    | some ls =>
      obtain ⟨rfl,rfl⟩ : v=u ∧ ls=ks := by simpa [place,hit] using ok
      exact ⟨List.mem_cons_self,Axis.sound _ _ _ (Axis.Work.value cs v ▸ hit)⟩

private theorem found_iff (cs : List (Cell n)) (axes : Axis.Aligned cs) (us : List (Signal n)) :
    (place cs us).found.isSome=true ↔ ∃u∈us, u∈outputs cs := by
  induction us with
  | nil => simp [place]
  | cons v us ih =>
    have test := Axis.complete cs axes v
    rw [←Axis.Work.value] at test
    cases hit : (Axis.Work.measure cs v).value with
    | none => simp [place,hit,ih,←test,hit] at *
    | some ls =>
      have yes : v∈outputs cs := test.mp (by simp [hit])
      simp [place,hit,yes]

theorem placement_work (cs : List (Cell n)) (us : List (Signal n)) :
    (place cs us).attempts≤us.length ∧
    (place cs us).indexedWork≤(place cs us).attempts * Axis.Work.budget n cs.length := by
  induction us with
  | nil => simp [place]
  | cons u us ih =>
    have cost := Axis.Work.bound cs u
    cases h : (Axis.Work.measure cs u).value with
    | some ks => simp [place,h,cost]
    | none =>
      simp only [place,h,List.length_cons,Nat.add_mul,Nat.one_mul]
      constructor <;> omega

def decode (cs : List (Cell r)) (t : Signal r) :=
  place (axisCells cs) (scan (basis cs) t).value

def solve (cs : List (Cell r)) (t : Signal r) : Option (List Choice) :=
  (decode cs t).found.map Prod.snd

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (ok : solve cs t=some ks) :
    reading cs ks=some t := by
  obtain ⟨⟨u,ls⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨mem,reads⟩ := placed _ _ _ _ hit
  rw [←Independent.replay,reads]
  exact congrArg some ((mem_scan ..).mp mem)

theorem complete (cs : List (Cell r)) (t : Signal r) :
    (solve cs t).isSome=true ↔ t∈outputs cs := by
  rw [Independent.fiber_iff]
  have ok := found_iff (axisCells cs) (Independent.aligned cs) (scan (basis cs) t).value
  have mapped (p : Option (Signal (basis cs).length × List Choice)) :
      (p.map Prod.snd).isSome=p.isSome := by cases p <;> rfl
  simpa only [solve,decode,mapped,mem_scan] using ok

theorem attempts (cs : List (Cell r)) (t : Signal r) :
    (decode cs t).attempts ≤ 2 ^ excess (basis cs) := by
  have cost := (placement_work (axisCells cs) (scan (basis cs) t).value).1
  rw [count] at cost
  unfold decode
  split at cost
  · exact cost
  · exact cost.trans (Nat.zero_le _)

theorem indexed_matching_work (cs : List (Cell r)) (t : Signal r) :
    (decode cs t).indexedWork ≤ 2 ^ excess (basis cs) * Axis.Work.budget (basis cs).length cs.length := by
  have cost := (placement_work (axisCells cs) (scan (basis cs) t).value).2
  simpa [decode,Independent.axisCells,Independent.axisCellsWith] using
    cost.trans (Nat.mul_le_mul_right _ (attempts cs t))

end PhysicalPnp.ClauseSyndrome.Fiber
