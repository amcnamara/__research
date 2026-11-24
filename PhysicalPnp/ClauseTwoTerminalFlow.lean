import PhysicalPnp.ClauseTwoTerminalTally

/-! A fresh splice can have even parity only when its two adjacent segments
agree. Eliminating the splices leaves one odd-parity requirement per stage. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Choice Cell)
open ClauseMatchedPairs.Syndrome (combined)
open scoped symmDiff

def rootMarks (c : ℕ) (x : Fin v→Choice) : Signal (v+c) :=
  combined (fun i=>if x i=.off then ∅ else {variableStage c i}) (List.finRange v)

def rightMark (W : Wiring v c q) (k : Fin q) (a : Choice) : Signal (v+c) :=
  if a=.right then {clauseStage v (W k).clauseId} else ∅

def marks (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) : List (Fin q)→Signal (v+c)
  | [] => rootMarks c x
  | k::ks => rightMark W k (y k) ∆ marks W x y ks

def consistent (W : Wiring v c q) (ids : List (Fin q)) (x : Fin v→Choice) (y : Fin q→Choice) :=
  ∀ k∈ids, y k=.left ↔ enabled W x k=true

private theorem code_combined (q : ℕ) (f : A→Signal n) (l : List A) :
    combined (fun i=>code q (f i)) l=code q (combined f l) := by
  induction l with
  | nil => simp [combined]
  | cons i is ih => simp [combined,ih,code_add]

private theorem empty_tally (W : Wiring v c q) (x : Fin v→Choice) (y : Fin q→Choice) :
    tally W [] x y=code q (rootMarks c x) := by
  have atVar (i : Fin v) : (rootCell W [] i).read (x i) =
      code q (if x i=.off then ∅ else {variableStage c i}) := by
    cases z : x i <;> simp [Cell.read,rootCell,atRoot,tip,stageEdge,z]
  simp only [tally,rootTally,extraTally,ClauseSyndrome.add_empty,atVar,code_combined,rootMarks]

private theorem forced (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (fresh : k∉ks)
    (x : Fin v→Choice) (y : Fin q→Choice) (s : Signal (v+c)) (hit : tally W (k::ks) x y=code q s) :
    y k=.left ↔ enabled W x k=true := by
  have absent := joint_outside k s
  rw [←hit,step] at absent
  have no : joint (v+c) k∉stageEdge q (clauseStage v (W k).clauseId) := by
    rw [←code_one]; exact joint_outside _ _
  have prior := fresh_tally W ks k fresh x y
  have link := split_contains W k ks fresh
  cases z : y k <;> cases g : enabled W x k <;>
    simp_all [gate,occurrenceCell,Cell.read,Finset.mem_symmDiff]

private theorem cancel (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (x : Fin v→Choice)
    (y : Fin q→Choice) (good : y k=.left ↔ enabled W x k=true) :
    gate (enabled W x k) (splitEdge W k ks) ∆ (occurrenceCell W k ks).read (y k) =
    code q (rightMark W k (y k)) := by
  cases z : y k <;> cases h : enabled W x k <;>
    simp_all [gate,occurrenceCell,Cell.read,rightMark]

theorem tally_iff (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup)
    (x : Fin v→Choice) (y : Fin q→Choice) (s : Signal (v+c)) :
    tally W ids x y=code q s ↔ consistent W ids x y ∧ marks W x y ids=s := by
  induction ids generalizing s with
  | nil =>
    rw [empty_tally,code_injective.eq_iff]
    simp [consistent,marks]
  | cons k ks ih =>
    obtain ⟨fresh,no⟩ := List.nodup_cons.mp nd
    let m := rightMark W k (y k)
    constructor
    · intro hit
      have here := forced W k ks fresh x y s hit
      rw [step,cancel W k ks x y here] at hit
      have old : tally W ks x y=code q (m ∆ s) := by
        simpa [m,code_add] using congrArg (fun z=>code q m ∆ z) hit
      obtain ⟨tail,ts⟩ := (ih no _).mp old
      exact ⟨by simpa [consistent] using And.intro here tail,by simp [marks,ts,m]⟩
    · rintro ⟨valid,matched⟩
      obtain ⟨here,tail⟩ : (y k=.left ↔ enabled W x k=true) ∧ consistent W ks x y := by
        simpa [consistent] using valid
      have eq : marks W x y ks=m ∆ s := by
        simpa [m,marks] using congrArg (fun z=>m ∆ z) matched
      have old := (ih no _).mpr ⟨tail,eq⟩
      simp [step,cancel W k ks x y here,old,code_add,m]

end PhysicalPnp.ClauseTwoTerminal
