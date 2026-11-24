import PhysicalPnp.ClauseSyndromeIndependentCoordinates

/-! Each ternary cell that offers at most one distinct nonzero signal represents
a freely selectable binary column. One pivot removes its effect from all other
readings. The data retained at that pivot restores a physical choice at its
original position. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient

open scoped symmDiff

def binary (c : Cell r) : Option Choice :=
  if c.right=∅ ∨ c.right=c.left then some .left else if c.left=∅ then some .right else none

theorem binary_reads (c : Cell r) (a : Choice) (found : binary c=some a) (q : Choice) :
    c.read q=∅ ∨ c.read q=c.read a := by
  unfold binary at found
  split at found
  · obtain rfl := Option.some.inj found
    cases q with
    | off=>exact Or.inl rfl
    | left=>exact Or.inr rfl
    | right=>exact ‹_ ∨ _›
  · split at found
    · obtain rfl := Option.some.inj found
      cases q with
      | off=>exact Or.inl rfl
      | left=>exact Or.inl ‹_›
      | right=>exact Or.inr rfl
    · contradiction

/-- When the free column is zero, every reading already represents its own coset. -/
def project (a s : Signal r) := if h : a.Nonempty then reduceAt a (a.min' h) s else s

@[simp] theorem project_zero (a : Signal r) : project a ∅=∅ := by
  unfold project; split <;> simp [reduce_zero]

theorem project_add (a u v : Signal r) : project a (u ∆ v)=project a u ∆ project a v := by
  unfold project; split <;> simp [reduce_add]

theorem project_eq (a u v : Signal r) : project a u=project a v ↔ u=v ∨ u=a ∆ v := by
  unfold project
  split
  · exact fiber _ _ (a.min'_mem _) _ _
  · have e:=Finset.not_nonempty_iff_eq_empty.mp ‹_›
    simp [e]

structure Frame (r : ℕ) where
  before : List (Cell r)
  cell : Cell r
  action : Choice
  after : List (Cell r)

def Frame.original (F : Frame r) := F.before ++ F.cell :: F.after
def Frame.live (F : Frame r) := F.before ++ F.after
def Frame.column (F : Frame r) := F.cell.read F.action
def Frame.next (F : Frame r) := F.live.map (Tile.liftCell (project F.column))

def locate : List (Cell r) → Option (Frame r)
  | []=>none
  | c::cs=>match binary c with
    | some a=>some ⟨[],c,a,cs⟩
    | none=>(locate cs).map fun F=>{F with before:=c::F.before}

theorem located (cs : List (Cell r)) (F : Frame r) (found : locate cs=some F) :
    F.original=cs ∧ binary F.cell=some F.action := by
  induction cs generalizing F with
  | nil=>simp [locate] at found
  | cons c cs ih=>
    cases h : binary c with
    | some a=>
      have eq : (⟨[],c,a,cs⟩ : Frame r)=F := by simpa [locate,h] using found
      subst F; exact ⟨rfl,h⟩
    | none=>
      have eq : (locate cs).map (fun g=>{g with before:=c::g.before})=some F := by
        simpa [locate,h] using found
      obtain ⟨g,yes,rfl⟩:=Option.map_eq_some_iff.mp eq
      obtain ⟨shape,valid⟩:=ih g yes
      exact ⟨congrArg (c::·) shape,valid⟩

theorem locate_none (cs : List (Cell r)) : locate cs=none ↔ ∀c∈cs,binary c=none := by
  induction cs with
  | nil=>simp [locate]
  | cons c cs ih=>cases h : binary c <;> simp [locate,h,ih]

theorem shrinks (F : Frame r) : F.next.length+1=F.original.length := by
  simp [Frame.next,Frame.original,Frame.live]; omega

private theorem remove_iff (F : Frame r) (t : Signal r) :
    t∈outputs F.original ↔ ∃a, F.cell.read a ∆ t∈outputs F.live := by
  constructor
  · intro ok
    obtain ⟨u,hu,rest⟩:=(outputs_split F.before (F.cell::F.after) t).mp ok
    obtain ⟨a,tail⟩:=(mem_cons ..).mp rest
    exact ⟨a,(outputs_split ..).mpr ⟨u,hu,by simpa only [symmDiff_left_comm u (F.cell.read a)] using tail⟩⟩
  · rintro ⟨a,ok⟩
    obtain ⟨u,hu,tail⟩:=(outputs_split F.before F.after _).mp ok
    exact (outputs_split ..).mpr ⟨u,hu,(mem_cons ..).mpr ⟨a,by
      simpa only [symmDiff_left_comm u (F.cell.read a)] using tail⟩⟩

/-- Exact elimination modulo the binary column, including a zero pivot. -/
theorem step_iff (F : Frame r) (valid : binary F.cell=some F.action) (t : Signal r) :
    project F.column t∈outputs F.next ↔ t∈outputs F.original := by
  rw [Frame.next,Tile.lifted_outputs _ (project_zero _) (project_add _),Finset.mem_image,remove_iff]
  constructor
  · rintro ⟨s,hit,eq⟩
    rcases (project_eq ..).mp eq with rfl|rfl
    · exact ⟨.off,by simpa [Cell.read]⟩
    · exact ⟨F.action,hit⟩
  · rintro ⟨a,hit⟩
    refine ⟨_,hit,(project_eq ..).mpr ?_⟩
    rcases binary_reads _ _ valid a with e|e
    · exact Or.inl (by simp [e])
    · exact Or.inr (by rw [e]; rfl)

/-- Insert a choice into an original ordered slot. Sound calls always have the
entire prefix of length i. -/
def put : ℕ→Choice→List Choice→List Choice
  | 0,a,ks=>a::ks
  | _+1,a,[]=>[a]
  | i+1,a,k::ks=>k::put i a ks

private theorem read_put (cs ds : List (Cell r)) (c : Cell r) (a : Choice) (ks : List Choice)
    (s : Signal r) (ok : reading (cs++ds) ks=some s) :
    reading (cs++c::ds) (put cs.length a ks)=some (c.read a ∆ s) := by
  induction cs generalizing ks s with
  | nil=>simp_all [put,reading]
  | cons h cs ih=>
    cases ks with
    | nil=>simp [reading] at ok
    | cons k ks=>
      obtain ⟨v,yes,rfl⟩:=Option.map_eq_some_iff.mp ok
      simp [put,reading,ih _ _ yes,symmDiff_left_comm (h.read k) (c.read a)]

def Frame.restore (F : Frame r) (t : Signal r) (ks : List Choice) : Option (List Choice) := do
  let s←reading F.live ks
  return put F.before.length (if s=t then .off else F.action) ks

theorem restore_step (F : Frame r) (t : Signal r) (ks : List Choice)
    (ok : reading F.next ks=some (project F.column t)) :
    ∃ls,F.restore t ks=some ls ∧ reading F.original ls=some t := by
  rw [Frame.next,Independent.map_reading _ (project_zero _) (project_add _)] at ok
  obtain ⟨s,yes,eq⟩:=Option.map_eq_some_iff.mp ok
  by_cases same : s=t
  · subst t
    refine ⟨put F.before.length .off ks,by simp [Frame.restore,yes],?_⟩
    simpa only [Cell.read,empty_add] using (read_put F.before F.after F.cell .off ks s yes)
  · have shifted:=((project_eq ..).mp eq).resolve_left same
    refine ⟨put F.before.length F.action ks,by simp [Frame.restore,yes,same],?_⟩
    simpa [shifted,Frame.column] using (read_put F.before F.after F.cell F.action ks s yes)

end PhysicalPnp.ClauseSyndrome.Quotient
