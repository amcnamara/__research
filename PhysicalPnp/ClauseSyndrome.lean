import PhysicalPnp.ParityBasis

/-! A two-site sensor prohibits installing both sites. Its three legal settings
contribute zero or one of two columns to a public vector of parity readings.
All operations here are binary symmetric differences of finite index sets. -/
namespace PhysicalPnp.ClauseSyndrome

open scoped symmDiff

abbrev Signal (r : ℕ) := Finset (Fin r)

@[simp] theorem empty_add (s : Signal r) : (∅ : Signal r) ∆ s=s := bot_symmDiff _
@[simp] theorem add_empty (s : Signal r) : s ∆ (∅ : Signal r)=s := symmDiff_bot _

structure Cell (r : ℕ) where
  left : Signal r
  right : Signal r
deriving DecidableEq

inductive Choice | off | left | right
deriving DecidableEq, Repr, Inhabited

def Cell.read (c : Cell r) : Choice → Signal r
  | .off => ∅
  | .left => c.left
  | .right => c.right

def outputs : List (Cell r) → Finset (Signal r)
  | [] => {∅}
  | c::cs =>
    let tails := outputs cs
    tails ∪ tails.image (fun s=>c.left ∆ s) ∪ tails.image (fun s=>c.right ∆ s)

def columns (cs : List (Cell r)) := cs.flatMap (fun c=>[c.left,c.right])

def span : List (Signal r) → Finset (Signal r)
  | [] => {∅}
  | v::vs =>
    let tails := span vs
    tails ∪ tails.image (fun s=>v ∆ s)

theorem mem_cons (c : Cell r) (cs : List (Cell r)) (s : Signal r) :
    s∈outputs (c::cs) ↔ ∃ k : Choice, c.read k ∆ s ∈ outputs cs := by
  have image (a : Signal r) :
      s∈(outputs cs).image (fun t=>a ∆ t) ↔ a ∆ s∈outputs cs := by
    constructor
    · rintro h
      obtain ⟨t,m,eq⟩:=Finset.mem_image.mp h
      simpa [←eq] using m
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,by simp⟩
  simp only [outputs,Finset.mem_union,image]
  constructor
  · rintro ((m|m)|m)
    · exact ⟨.off,by simpa [Cell.read]⟩
    · exact ⟨.left,m⟩
    · exact ⟨.right,m⟩
  · rintro ⟨k,m⟩
    cases k with
    | off => exact Or.inl (Or.inl (by simpa [Cell.read] using m))
    | left => exact Or.inl (Or.inr m)
    | right => exact Or.inr m

theorem mem_span_cons (v : Signal r) (vs : List (Signal r)) (s : Signal r) :
    s∈span (v::vs) ↔ s∈span vs ∨ v ∆ s∈span vs := by
  simp only [span,Finset.mem_union,Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨t,m,eq⟩; simpa [←eq] using m
  · intro m; exact ⟨_,m,by simp⟩

@[simp] theorem zero_span (vs : List (Signal r)) : ∅∈span vs := by
  induction vs with
  | nil=>simp [span]
  | cons v vs ih=>exact (mem_span_cons ..).mpr (Or.inl ih)

theorem sub_span (a : Signal r) (vs : List (Signal r)) : span vs ⊆ span (a::vs) :=
  fun _ h=>(mem_span_cons ..).mpr (Or.inl h)

theorem generator (xs : List (Signal r)) (v : Signal r) (mem : v∈xs) : v∈span xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact (mem_span_cons ..).mpr (Or.inr (by simpa only [symmDiff_self] using zero_span xs))
    · exact sub_span _ _ (ih rest)

theorem span_add (vs : List (Signal r)) (u v : Signal r) (hu : u∈span vs) (hv : v∈span vs) :
    u ∆ v∈span vs := by
  induction vs generalizing u v with
  | nil => simp [span] at *
           simp_all
  | cons a vs ih =>
    rw [mem_span_cons] at hu hv ⊢
    rcases hu with x|x <;> rcases hv with y|y
    · exact Or.inl (ih _ _ x y)
    · exact Or.inr (by simpa only [symmDiff_left_comm] using ih _ _ x y)
    · exact Or.inr (by simpa only [symmDiff_assoc] using ih _ _ x y)
    · have both:=ih _ _ x y
      rw [symmDiff_assoc,symmDiff_left_comm u a,symmDiff_symmDiff_cancel_left] at both
      exact Or.inl both

theorem span_split (vs ws : List (Signal r)) (s : Signal r) :
    s∈span (vs++ws) ↔ ∃a∈span vs, a ∆ s∈span ws := by
  induction vs generalizing s with
  | nil=>simp [span]
  | cons v vs ih=>
    rw [List.cons_append,mem_span_cons,ih,ih]
    constructor
    · rintro (⟨a,ha,ok⟩|⟨a,ha,ok⟩)
      · exact ⟨a,sub_span _ _ ha,ok⟩
      · exact ⟨v ∆ a,(mem_span_cons ..).mpr (Or.inr (by simpa)),
          by simpa only [symmDiff_assoc,symmDiff_left_comm v a] using ok⟩
    · rintro ⟨a,ha,ok⟩
      rcases (mem_span_cons ..).mp ha with h|h
      · exact Or.inl ⟨a,h,ok⟩
      · refine Or.inr ⟨v ∆ a,h,?_⟩
        simpa only [symmDiff_assoc,symmDiff_left_comm a v,symmDiff_symmDiff_cancel_left] using ok

theorem outputs_span (cs : List (Cell r)) : outputs cs ⊆ span (columns cs) := by
  induction cs with
  | nil => exact fun _ h=>h
  | cons c cs ih =>
    intro s h
    obtain ⟨k,ok⟩ := (mem_cons ..).mp h
    change s∈span (c.left::c.right::columns cs)
    rw [mem_span_cons,mem_span_cons]
    cases k with
    | off => exact Or.inl (Or.inl (ih (by simpa [Cell.read] using ok)))
    | left => exact Or.inr (sub_span _ _ (ih ok))
    | right => exact Or.inl (Or.inr (ih ok))

/-- A witness has exactly one action for each sensor in the supplied order. -/
def reading : List (Cell r) → List Choice → Option (Signal r)
  | [],[]=>some ∅
  | c::cs,k::ks=>(reading cs ks).map (fun s=>c.read k ∆ s)
  | _,_=>none

theorem reachable (cs : List (Cell r)) (s : Signal r) :
    s∈outputs cs ↔ ∃ks,reading cs ks=some s := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro h; have eq : s=∅ := by simpa [outputs] using h
      exact ⟨[],eq ▸ rfl⟩
    · rintro ⟨ks,h⟩; cases ks <;> simp_all [reading,outputs]
  | cons c cs ih=>
    rw [mem_cons]
    constructor
    · rintro ⟨k,ok⟩
      obtain ⟨ks,eq⟩ := (ih _).mp ok
      exact ⟨k::ks,by simp [reading,eq]⟩
    · rintro ⟨ks,h⟩
      cases ks with
      | nil=>simp [reading] at h
      | cons k ks=>
        obtain ⟨t,eq,final⟩ := Option.map_eq_some_iff.mp h
        exact ⟨k,(ih _).mpr ⟨ks,by simpa [←final] using eq⟩⟩

end PhysicalPnp.ClauseSyndrome
