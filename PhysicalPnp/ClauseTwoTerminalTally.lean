import PhysicalPnp.ClauseTwoTerminalBoard

/-! Compute the complete parity tally from a variable switch choice and an
occurrence switch choice at each public address. A subdivision changes one
selected variable edge by exactly its new short edge. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Choice Cell)
open ClauseMatchedPairs.Syndrome (combined)
open scoped symmDiff

def rootTally (W : Wiring v c q) (ids : List (Fin q)) (x : Fin v→Choice) :=
  combined (fun i=>(rootCell W ids i).read (x i)) (List.finRange v)

def extraTally (W : Wiring v c q) (y : Fin q→Choice) : List (Fin q) → Signal (Size v c q)
  | [] => ∅
  | k::ks => (occurrenceCell W k ks).read (y k) ∆ extraTally W y ks

def tally (W : Wiring v c q) (ids : List (Fin q)) (x : Fin v→Choice) (y : Fin q→Choice) :=
  rootTally W ids x ∆ extraTally W y ids

def side (b : Bool) : Choice := if b then .left else .right

def enabled (W : Wiring v c q) (x : Fin v→Choice) (k : Fin q) : Bool :=
  decide (x (W k).variableId=side (W k).blocked)

def gate (b : Bool) (s : Signal n) := if b then s else ∅

private theorem distribute (f g : A→Signal r) (ids : List A) :
    combined (fun i=>f i ∆ g i) ids=combined f ids ∆ combined g ids := by
  induction ids with
  | nil => simp [combined]
  | cons i ids ih => rw [combined,ih,combined,combined]; ac_rfl

private theorem pulse [DecidableEq A] (i : A) (d : Signal r) (ids : List A) (nd : ids.Nodup) :
    combined (fun j=>if j=i then d else ∅) ids = if i∈ids then d else ∅ := by
  induction ids with
  | nil => simp [combined]
  | cons j ids ih =>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    by_cases eq : j=i
    · subst j; simp [combined,ih tail,fresh]
    · simp [combined,ih tail,eq,Ne.symm eq]

private theorem changed_lane (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (i : Fin v) (b : Bool) :
    atRoot W (k::ks) i b =
      (if i=(W k).variableId ∧ b=(W k).blocked then splitEdge W k ks else ∅) ∆ atRoot W ks i b := by
  by_cases same : i=(W k).variableId ∧ b=(W k).blocked
  · obtain ⟨rfl,rfl⟩ := same
    simp only [atRoot,tip,and_self,if_true,splitEdge]
    rw [symmDiff_comm,splice]
  · simp [atRoot,tip,same]

private theorem changed_cell (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (x : Fin v→Choice) (i : Fin v) :
    (rootCell W (k::ks) i).read (x i)=
    (if i=(W k).variableId then gate (enabled W x k) (splitEdge W k ks) else ∅) ∆
      (rootCell W ks i).read (x i) := by
  by_cases hi : i=(W k).variableId
  · subst i
    cases h : x (W k).variableId <;> cases b : (W k).blocked <;>
      simp [rootCell,Cell.read,enabled,gate,side,h,b,changed_lane]
  · cases h : x i <;> simp [rootCell,Cell.read,changed_lane,hi]

theorem changed_root (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (x : Fin v→Choice) :
    rootTally W (k::ks) x=gate (enabled W x k) (splitEdge W k ks) ∆ rootTally W ks x := by
  unfold rootTally
  simp only [changed_cell]
  rw [distribute,pulse _ _ _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

theorem step (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (x : Fin v→Choice) (y : Fin q→Choice) :
    tally W (k::ks) x y=
      (gate (enabled W x k) (splitEdge W k ks) ∆ (occurrenceCell W k ks).read (y k)) ∆ tally W ks x y := by
  rw [tally,changed_root,extraTally,tally]
  ac_rfl

theorem split_contains (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (fresh : k∉ks) :
    joint (v+c) k∈splitEdge W k ks := by
  simp [splitEdge,edge,Finset.mem_symmDiff,(fresh_tip W ks k fresh _ _).symm]

theorem fresh_tally (W : Wiring v c q) (ks : List (Fin q)) (k : Fin q) (fresh : k∉ks) (x y) :
    joint (v+c) k∉tally W ks x y := by
  have base (a : Fin (v+c)) : joint (v+c) k∉stageEdge q a := by
    rw [←code_one]; exact joint_outside _ _
  have root (ids : List (Fin v)) :
      joint (v+c) k∉combined (fun i=>(rootCell W ks i).read (x i)) ids := by
    induction ids with
    | nil => simp [combined]
    | cons i ids ih =>
      cases z : x i <;> simp [combined,z,rootCell,Cell.read,atRoot,edge,Finset.mem_symmDiff,ih,
        (apart _ _).symm,(fresh_tip W ks k fresh _ _).symm]
      all_goals exact ih
  have more (js : List (Fin q)) (no : k∉js) : joint (v+c) k∉extraTally W y js := by
    induction js with
    | nil => simp [extraTally]
    | cons j js ih =>
      obtain ⟨ne,ht⟩ : k≠j ∧ k∉js := by simpa using no
      have diff : joint (v+c) k≠joint (v+c) j := fun e=>ne (joint_injective e)
      cases z : y j <;> simp [extraTally,z,occurrenceCell,Cell.read,splitEdge,edge,Finset.mem_symmDiff,
        (fresh_tip W js k ht _ _).symm,diff,base,ih ht]
  simp [tally,rootTally,Finset.mem_symmDiff,root,more ks fresh]

end PhysicalPnp.ClauseTwoTerminal
