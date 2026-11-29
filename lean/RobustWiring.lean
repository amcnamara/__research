import RobustIncidence

/-! The hub gluings, passive gate attachments, and final compact numbered fiber names.
    Every assignment of the fifteen edge colors is covered, including the printer's greedy coloring. -/
namespace RobustLift

abbrev Colors (n : Nat) := Wire n → Nat → Nat → Fin 15

inductive Cell (n : Nat) where
  | gate (o : Occ n) (i : Nat)
  | hub (k : Wire n) (p : Nat)
deriving Repr, DecidableEq

def hubPin (m : Fin 6) : Fin 39 := ⟨13*((m.val/2+1)%3)+12,by omega⟩

def colorPin (c : Fin 15) : Fin 39 := ⟨13*(c.val/6)+c.val%6,by have := c.isLt; omega⟩

def link (color : Nat → Nat → Fin 15) (v u : Nat) :=
  let lo := min v u
  let hi := max v u
  let k := (colorPin (color lo hi)).val
  (39*lo+k,39*hi+k)

def joins (s : Nat) (color : Nat → Nat → Fin 15) :=
  (vertices s).flatMap fun v => (List.finRange 8).map fun j => link color v (neighbor s v j)

def rep : List (Nat × Nat) → Nat → Nat
  | [],i => i
  | (a,b)::rs,i => let x := rep rs i; if x=b then a else x

def glue (rs : List (Nat × Nat)) (e : Nat × Nat) :=
  (rep rs e.1,rep rs e.2)::rs

private theorem glue_keeps (rs : List (Nat × Nat)) (e : Nat × Nat) (a b : Nat) (h : rep rs a=rep rs b) :
    rep (glue rs e) a=rep (glue rs e) b := by simp [glue,rep,h]

private theorem glue_now (rs : List (Nat × Nat)) (e : Nat × Nat) :
    rep (glue rs e) e.1=rep (glue rs e) e.2 := by
  by_cases h : rep rs e.1=rep rs e.2 <;> simp [glue,rep,h]

private theorem keep_all (es rs : List (Nat × Nat)) (a b : Nat) (h : rep rs a=rep rs b) :
    rep (es.foldl glue rs) a=rep (es.foldl glue rs) b := by
  induction es generalizing rs with
  | nil => exact h
  | cons e es ih => exact ih (glue rs e) (glue_keeps rs e a b h)

theorem all_glued (es rs : List (Nat × Nat)) (e : Nat × Nat) (h : e ∈ es) :
    rep (es.foldl glue rs) e.1=rep (es.foldl glue rs) e.2 := by
  induction es generalizing rs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq | hm
    · subst x; exact keep_all xs (glue rs e) e.1 e.2 (glue_now rs e)
    · exact ih (glue rs x) hm

def rawHub (F : Formula n) (c : Colors n) (h : Hub n) (i : Nat) : Cell n :=
  .hub h.1 (rep ((joins (side F h.1) (c h.1)).foldl glue []) (39*h.2+i))

def rawGate (F : Formula n) (c : Colors n) (o : Occ n) (i : Nat) : Cell n :=
  if i=attachIndex o.2 then rawHub F c (placed F o) (hubPin o.2).val else .gate o i

theorem raw_seam (F : Formula n) (c : Colors n) (k : Wire n)
    (v : Nat) (hv : v ∈ vertices (side F k)) (j : Fin 8) :
    ∃ i : Fin 39, rawHub F c (k,v) i.val=rawHub F c (k,neighbor (side F k) v j) i.val := by
  let u := neighbor (side F k) v j
  let i := colorPin (c k (min v u) (max v u))
  let es := joins (side F k) (c k)
  have hm : link (c k) v u ∈ es := List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨j,fin_mem j,rfl⟩⟩
  have seam := all_glued es [] _ hm
  change rep (es.foldl glue []) (39*min v u+i.val)=rep (es.foldl glue []) (39*max v u+i.val) at seam
  refine ⟨i,congrArg (Cell.hub k) ?_⟩
  by_cases h : v≤u
  · simpa only [Nat.min_eq_left h,Nat.max_eq_right h] using seam
  · have h' : u≤v := by omega
    simpa only [Nat.min_eq_right h',Nat.max_eq_left h'] using seam.symm

def rawCells (F : Formula n) (c : Colors n) :=
  (occurrences F).flatMap (fun o => (List.range 15).map (rawGate F c o)) ++
  (hubs F).flatMap (fun h => (List.range 39).map (rawHub F c h))

/-- Original uncompressed fiber number, including positions subsequently identified. -/
def original (F : Formula n) : Cell n → Nat
  | .gate (g,m) i => 90*(gates F).idxOf g+15*m.val+i
  | .hub k p => 90*(gates F).length + 39*total (fun t => side F t*side F t)
      ((wires F).take ((wires F).idxOf k)) + p

def squash [DecidableEq α] (xs : List α) : List α :=
  xs.foldr (fun x rest => if rest.head?=some x then rest else x::rest) []

private theorem head_mem' {xs : List α} (h : xs.head?=some x) : x ∈ xs := by
  cases xs with
  | nil => cases h
  | cons a xs => have eq := Option.some.inj h; simp [eq]

theorem mem_squash [DecidableEq α] (xs : List α) (x : α) : x ∈ squash xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change x ∈ (if (squash xs).head?=some a then squash xs else a::squash xs) ↔ x ∈ a::xs
    split
    · rename_i h
      have hit := head_mem' h
      constructor
      · intro hx; exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro hx; rcases List.mem_cons.mp hx with rfl|h'
        · exact hit
        · exact ih.mpr h'
    · simp [ih]

def roster (F : Formula n) (c : Colors n) := squash ((rawCells F c).mergeSort
    (fun a b => decide (original F a ≤ original F b)))

theorem roster_mem (F : Formula n) (c : Colors n) (f : Cell n) : f ∈ roster F c ↔ f ∈ rawCells F c := by
  simp [roster,mem_squash]

theorem occ_mem (F : Formula n) (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) : (g,m) ∈ occurrences F :=
  List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨m,fin_mem m,rfl⟩⟩

theorem gate_listed (F : Formula n) (c : Colors n) (o : Occ n) (ho : o ∈ occurrences F)
    (i : Nat) (hi : i<15) : rawGate F c o i ∈ roster F c :=
  (roster_mem ..).mpr (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨o,ho,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))

theorem hub_listed (F : Formula n) (c : Colors n) (h : Hub n) (hh : h ∈ hubs F)
    (i : Nat) (hi : i<39) : rawHub F c h i ∈ roster F c :=
  (roster_mem ..).mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,hh,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))

def gateNames (F : Formula n) (c : Colors n) (g : GateID n) : GateNames :=
  fun m i => (roster F c).idxOf (rawGate F c (g,m) i)

def hubNames (F : Formula n) (c : Colors n) (h : Hub n) (i : Nat) :=
  (roster F c).idxOf (rawHub F c h i)

theorem common_gate_pin (F : Formula n) (c : Colors n) (g : GateID n) (m : Fin 6) :
    gateNames F c g m (attachIndex m)=hubNames F c (placed F (g,m)) (hubPin m).val := by
  simp [gateNames,hubNames,rawGate]

theorem common_wire_pin (F : Formula n) (c : Colors n) (k : Wire n) (v : Nat)
    (hv : v ∈ vertices (side F k)) (j : Fin 8) :
    ∃ i : Fin 39, hubNames F c (k,v) i.val=hubNames F c (k,neighbor (side F k) v j) i.val := by
  obtain ⟨i,eq⟩ := raw_seam F c k v hv j
  exact ⟨i,congrArg ((roster F c).idxOf) eq⟩

end RobustLift
