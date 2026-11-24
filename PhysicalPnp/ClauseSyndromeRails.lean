import PhysicalPnp.ClauseSyndromeWork

/-! Choose one permitted nonzero action in each cell and solve the resulting
linear system over all cells at once. Trying both fixed rail conventions before
block search preserves completeness and can bypass a failed local cover test. -/
namespace PhysicalPnp.ClauseSyndrome.Rails

open scoped symmDiff

def bitReading : List (Signal r) → List Bool → Option (Signal r)
  | [],[]=>some ∅
  | a::xs,b::bs=>(bitReading xs bs).map (fun s=>if b then a ∆ s else s)
  | _,_=>none

/-- Use exactly one membership test per column and materialize a bit word.
A test decides whether the remaining columns can supply the current target. -/
def chooseBits : List (Signal r) → Signal r → Counted (Option (List Bool))
  | [],t=>⟨if t=∅ then some [] else none,0⟩
  | a::xs,t=>
    let take := !gauss xs t
    let rest := chooseBits xs (if take then a ∆ t else t)
    ⟨rest.value.map (take::·),rest.calls+1⟩

theorem calls (xs : List (Signal r)) (t : Signal r) : (chooseBits xs t).calls=xs.length := by
  induction xs generalizing t with
  | nil=>rfl
  | cons a xs ih=>simp [chooseBits,ih]

theorem bits_sound (xs : List (Signal r)) (t : Signal r) (word : List Bool)
    (found : (chooseBits xs t).value=some word) : bitReading xs word=some t := by
  induction xs generalizing t word with
  | nil=>
    by_cases z : t=∅ <;> simp [chooseBits,z] at found
    subst word; simpa [bitReading] using z.symm
  | cons a xs ih=>
    obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp found
    by_cases h : gauss xs t=true
    · simp only [h,Bool.not_true,if_false,Bool.false_eq_true] at ok ⊢
      simp [bitReading,ih _ _ ok]
    · have no := Bool.eq_false_iff.mpr h
      simp only [no,Bool.not_false,if_true] at ok ⊢
      simp [bitReading,ih _ _ ok]

theorem possible (xs : List (Signal r)) (t : Signal r) :
    (chooseBits xs t).value.isSome=true ↔ t∈span xs := by
  induction xs generalizing t with
  | nil=>by_cases h : t=∅ <;> simp [chooseBits,span,h]
  | cons a xs ih=>
    rw [mem_span_cons]
    by_cases h : gauss xs t=true
    · simp [chooseBits,h,ih,(gauss_iff ..).mp h]
    · have no : t∉span xs := fun m=>h ((gauss_iff ..).mpr m)
      simp [chooseBits,h,no,ih]

def column (p : Cell r × Bool) := if p.2 then p.1.right else p.1.left
def action (side used : Bool) := if used then (if side then Choice.right else Choice.left) else Choice.off

def translate (ps : List (Cell r × Bool)) (word : List Bool) :=
  ps.zipWith (fun p b=>action p.2 b) word

theorem translate_correct (ps : List (Cell r × Bool)) (word : List Bool) (t : Signal r)
    (ok : bitReading (ps.map column) word=some t) :
    reading (ps.map Prod.fst) (translate ps word)=some t := by
  induction ps generalizing word t with
  | nil=>cases word <;> simp_all [bitReading,reading,translate]
  | cons p ps ih=>
    cases word with
    | nil=>simp [bitReading] at ok
    | cons b bs=>
      obtain ⟨s,h,rfl⟩:=Option.map_eq_some_iff.mp ok
      have tail := ih _ _ h
      rcases p with ⟨c,side⟩
      change (reading (ps.map Prod.fst) (translate ps bs)).map _=_
      rw [tail]
      cases side <;> cases b <;> simp [action,column,Cell.read]

def write (ps : List (Cell r × Bool)) (t : Signal r) : Option (List Choice) :=
  (chooseBits (ps.map column) t).value.map (translate ps)

theorem write_sound (ps : List (Cell r × Bool)) (t : Signal r) (ks : List Choice)
    (found : write ps t=some ks) : reading (ps.map Prod.fst) ks=some t := by
  obtain ⟨bs,ok,rfl⟩:=Option.map_eq_some_iff.mp found
  exact translate_correct _ _ _ (bits_sound _ _ _ ok)

theorem write_iff (ps : List (Cell r × Bool)) (t : Signal r) :
    (write ps t).isSome=true ↔ t∈span (ps.map column) := by
  simp [write,possible]

def fixed (cs : List (Cell r)) (b : Bool) := cs.map (fun c=>(c,b))

@[simp] theorem fixed_cells (cs : List (Cell r)) (b : Bool) : (fixed cs b).map Prod.fst=cs := by
  simp [fixed,List.map_map,Function.comp_def]

theorem fixed_iff (cs : List (Cell r)) (b : Bool) (t : Signal r) :
    (write (fixed cs b) t).isSome=true ↔ t∈span (cs.map (fun c=>if b then c.right else c.left)) := by
  simp [write_iff,fixed,List.map_map,column,Function.comp_def]

def tryBoth (gs : List (List (Cell r))) (t : Signal r) :=
  (write (fixed gs.flatten false) t).orElse fun _ =>
  (write (fixed gs.flatten true) t).orElse fun _ => (build gs).run t

theorem tryBoth_sound (gs : List (List (Cell r))) (t : Signal r) (ks : List Choice)
    (found : tryBoth gs t=some ks) : reading gs.flatten ks=some t := by
  cases a : write (fixed gs.flatten false) t with
  | some out=>
    have eq : out=ks := by simpa [tryBoth,a] using found
    subst ks; simpa using write_sound _ t out a
  | none=>
    cases b : write (fixed gs.flatten true) t with
    | some out=>
      have eq : out=ks := by simpa [tryBoth,a,b] using found
      subst ks; simpa using write_sound _ t out b
    | none=>exact sound _ _ _ (by simpa [tryBoth,a,b] using found)

theorem tryBoth_complete (gs : List (List (Cell r))) (t : Signal r) :
    (tryBoth gs t).isSome=true ↔ t∈outputs gs.flatten := by
  constructor
  · rintro hit
    obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp hit
    exact (reachable ..).mpr ⟨ks,tryBoth_sound _ _ _ h⟩
  · intro h
    cases a : write (fixed gs.flatten false) t <;> cases b : write (fixed gs.flatten true) t <;>
      simp [tryBoth,a,b,(complete gs t).mpr h]

theorem no_search (gs : List (List (Cell r))) (t : Signal r)
    (ready : t∈span (gs.flatten.map Cell.left)) :
    ∃ks,write (fixed gs.flatten false) t=some ks ∧ tryBoth gs t=some ks ∧ reading gs.flatten ks=some t := by
  have accepted : (write (fixed gs.flatten false) t).isSome=true := (fixed_iff ..).mpr (by simpa using ready)
  obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp accepted
  exact ⟨ks,h,by simp [tryBoth,h],by simpa using write_sound _ t ks h⟩

end PhysicalPnp.ClauseSyndrome.Rails
