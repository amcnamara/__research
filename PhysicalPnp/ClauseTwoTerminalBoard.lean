import PhysicalPnp.ClauseTwoTerminalBoundary

/-! One stage per variable and per clause. A literal occurrence subdivides
the variable lane that makes it false. Its switch can use that subdivision
edge or the edge through its clause stage. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Cell Choice)
open scoped symmDiff

structure Request (v c : ℕ) where
  variableId : Fin v
  blocked : Bool
  clauseId : Fin c
deriving DecidableEq, Repr

abbrev Wiring (v c q : ℕ) := Fin q → Request v c
abbrev Size (v c q : ℕ) := (v+c+1)+q

def variableStage (c : ℕ) (i : Fin v) : Fin (v+c) := Fin.castAdd c i
def clauseStage (v : ℕ) (i : Fin c) : Fin (v+c) := Fin.natAdd v i

def port (q : ℕ) (i : Fin (s+1)) : Fin (s+1+q) := Fin.castAdd q i
def joint (s : ℕ) (k : Fin q) : Fin (s+1+q) := Fin.natAdd (s+1) k

theorem apart (i : Fin (s+1)) (k : Fin q) : port q i≠joint s k := by
  intro eq
  have h : i.val=s+1+k.val := congrArg Fin.val eq
  omega

theorem joint_injective : Function.Injective (joint s (q:=q)) :=
  (Fin.natAddEmb (s+1)).injective

def stageEdge (q : ℕ) (i : Fin s) := edge (port q i.castSucc) (port q i.succ)

def code (q : ℕ) (s : Signal n) : Signal (n+1+q) := (boundary s).map (Fin.castAddEmb q)

@[simp] theorem code_empty : code q (∅ : Signal n)=∅ := by simp [code]

theorem code_add (q : ℕ) (s t : Signal n) : code q (s ∆ t)=code q s ∆ code q t := by
  simp [code,boundary_add,map_add]

@[simp] theorem code_one (q : ℕ) (i : Fin n) : code q {i}=stageEdge q i := by
  simp [code,stageEdge,edge,boundary_one,map_add,port]

theorem code_injective : Function.Injective (code q (n:=n)) :=
  (Finset.map_injective _).comp boundary_injective

theorem joint_outside (k : Fin q) (t : Signal s) : joint s k∉code q t := by
  intro h
  obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
  exact apart i k eq

theorem stage_two (q : ℕ) (i : Fin s) : (stageEdge q i).card=2 := by
  apply edge_two
  intro eq
  have bad : i.val=i.val+1 := congrArg Fin.val eq
  omega

theorem target_two (s q : ℕ) (pos : 0<s) : (code q (Finset.univ : Signal s)).card=2 := by
  rw [code,Finset.card_map,boundary_all]
  apply edge_two
  intro h
  have eq : 0=s := congrArg Fin.val h
  omega

def tip (W : Wiring v c q) : List (Fin q) → Fin v → Bool → Fin (Size v c q)
  | [],i,_ => port q (variableStage c i).succ
  | k::ks,i,b =>
    if i=(W k).variableId ∧ b=(W k).blocked then joint (v+c) k else tip W ks i b

def atRoot (W : Wiring v c q) (ks : List (Fin q)) (i : Fin v) (b : Bool) :=
  edge (port q (variableStage c i).castSucc) (tip W ks i b)

def rootCell (W : Wiring v c q) (ks : List (Fin q)) (i : Fin v) : Cell (Size v c q) :=
  ⟨atRoot W ks i true,atRoot W ks i false⟩

def splitEdge (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) :=
  edge (tip W ks (W k).variableId (W k).blocked) (joint (v+c) k)

def occurrenceCell (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) : Cell (Size v c q) :=
  ⟨splitEdge W k ks,stageEdge q (clauseStage v (W k).clauseId)⟩

def occurrences (W : Wiring v c q) : List (Fin q) → List (Cell (Size v c q))
  | [] => []
  | k::ks => occurrenceCell W k ks :: occurrences W ks

def cells (W : Wiring v c q) (ids : List (Fin q)) :=
  (List.finRange v).map (rootCell W ids) ++ occurrences W ids

theorem slots (W : Wiring v c q) (ids : List (Fin q)) : (cells W ids).length=v+ids.length := by
  have len (js : List (Fin q)) : (occurrences W js).length=js.length := by
    induction js <;> simp_all [occurrences]
  simp [cells,len]

theorem fresh_tip (W : Wiring v c q) (ks : List (Fin q)) (k : Fin q) (fresh : k∉ks) (i b) :
    tip W ks i b≠joint (v+c) k := by
  induction ks with
  | nil => exact apart _ _
  | cons h hs ih =>
    simp only [List.mem_cons,not_or] at fresh
    rw [tip]
    split
    · exact fun eq=>fresh.1 (joint_injective eq).symm
    · exact ih fresh.2

theorem start_tip (W : Wiring v c q) (ks : List (Fin q)) (i b) :
    port q (variableStage c i).castSucc≠tip W ks i b := by
  induction ks with
  | nil => intro eq
           have ne : i.val=i.val+1 := congrArg Fin.val eq
           omega
  | cons h hs ih => rw [tip]; split; exact apart _ _; exact ih

/-- Both active options of every switch toggle exactly two distinct junctions. -/
theorem two_sites (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup) :
    ∀a∈cells W ids, a.left.card=2 ∧ a.right.card=2 := by
  have tail (ks : List (Fin q)) (no : ks.Nodup) :
      ∀a∈occurrences W ks,a.left.card=2 ∧ a.right.card=2 := by
    induction ks with
    | nil => simp [occurrences]
    | cons k ks ih =>
      rw [List.nodup_cons] at no
      intro a ha
      rcases List.mem_cons.mp ha with rfl|rest
      · exact ⟨edge_two _ _ (fresh_tip W ks k no.1 _ _),stage_two ..⟩
      · exact ih no.2 a rest
  intro a ha
  rcases List.mem_append.mp ha with root|rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp root
    exact ⟨edge_two _ _ (start_tip W ids i true),edge_two _ _ (start_tip W ids i false)⟩
  · exact tail ids nd a rest

end PhysicalPnp.ClauseTwoTerminal
