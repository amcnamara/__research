import PhysicalPnp.ClauseSyndromeReader

/-! Public cut support and the retirement test. A parity coordinate becomes
irreversible immediately after its last possible occurrence. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

open scoped symmDiff

def scope (c : Cell r) := c.left ∪ c.right

def support : List (Cell r) → Signal r
  | [] => ∅
  | c::cs => scope c ∪ support cs

def bag (pre post : List (Cell r)) := support pre ∩ support post

@[simp] theorem support_append (cs ds : List (Cell r)) :
    support (cs++ds)=support cs ∪ support ds := by
  induction cs with
  | nil => simp [support]
  | cons c cs ih => simp [support,ih,Finset.union_assoc]

theorem read_subset (c : Cell r) (k : Choice) : c.read k ⊆ scope c := by
  cases k <;> simp [Cell.read,scope]

theorem output_subset (cs : List (Cell r)) (p : Signal r) (mem : p∈outputs cs) :
    p⊆support cs := by
  induction cs generalizing p with
  | nil => simpa [outputs,support] using mem
  | cons c cs ih =>
    obtain ⟨k,hk⟩ := (mem_cons c cs p).mp mem
    intro i hi
    by_cases hc : i∈scope c
    · exact Finset.mem_union_left _ hc
    · have hn : i∉c.read k := fun h => hc (read_subset c k h)
      apply Finset.mem_union_right
      exact ih _ hk (by simp [Finset.mem_symmDiff,hn,hi])

theorem output_snoc (cs : List (Cell r)) (c : Cell r) (p : Signal r) :
    p∈outputs (cs++[c]) ↔ ∃v∈outputs cs, ∃k : Choice, p=v ∆ c.read k := by
  rw [outputs_split]
  constructor
  · rintro ⟨v,hv,last⟩
    obtain ⟨k,hk⟩ := (mem_cons c [] _).mp last
    have eq : c.read k ∆ (v ∆ p)=∅ := by simpa [outputs] using hk
    have hu := congrArg (fun a : Signal r => c.read k ∆ a) eq
    have hp := congrArg (fun a : Signal r => v ∆ a) (show v ∆ p=c.read k by simpa using hu)
    exact ⟨v,hv,k,by simpa using hp⟩
  · rintro ⟨v,hv,k,rfl⟩
    exact ⟨v,hv,(mem_cons ..).mpr ⟨k,by simp [outputs]⟩⟩

/-- Coordinates outside the unfinished support have their final requested value. -/
def Agrees (p target future : Signal r) : Prop :=
  ∀ i, i∉future → (i∈p ↔ i∈target)

theorem next_key (p u U S : Signal r) :
    ((p∩(U∪S)) ∆ u)∩S = (p ∆ u)∩S := by
  ext i
  by_cases hi : i∈S <;> simp [Finset.mem_symmDiff,hi]

theorem retire (p target U S u : Signal r) (hu : u⊆U) :
    Agrees (p ∆ u) target S ↔ Agrees p target (U∪S) ∧
      ((p∩(U∪S)) ∆ u)∩(U\S) = target∩(U\S) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hs : i∉S := fun m=>hi (Finset.mem_union_right _ m)
      have hn : i∉u := fun m=>hi (Finset.mem_union_left _ (hu m))
      simpa [Finset.mem_symmDiff,hn] using h i hs
    · ext i
      by_cases hU : i∈U <;> by_cases hS : i∈S <;>
        simp_all [Finset.mem_symmDiff,Agrees]
  · rintro ⟨h,eq⟩ i hS
    by_cases hU : i∈U
    · have both := Finset.ext_iff.mp eq i
      simpa [Finset.mem_symmDiff,hU,hS] using both
    · have hn : i∉u := fun m=>hU (hu m)
      simpa [Finset.mem_symmDiff,hn] using h i (by simp [hU,hS])

/-- Largest simultaneous set of previously touched and still changeable coordinates. -/
def remainingWidth (past : Signal r) : List (Cell r) → ℕ
  | [] => 0
  | c::cs => max (past∩support (c::cs)).card (remainingWidth (past∪scope c) cs)

def width (cs : List (Cell r)) := remainingWidth ∅ cs

theorem width_at (pre post : List (Cell r)) : (bag pre post).card ≤ width (pre++post) := by
  have aux (prior : Signal r) :
      ((prior∪support pre)∩support post).card ≤ remainingWidth prior (pre++post) := by
    induction pre generalizing prior with
    | nil =>
      cases post with
      | nil => simp [support,remainingWidth]
      | cons c cs => simpa only [support,Finset.union_empty,List.nil_append,remainingWidth] using
          (le_max_left ((prior∩support (c::cs)).card) (remainingWidth (prior∪scope c) cs))
    | cons c cs ih =>
      change _ ≤ max _ (remainingWidth (prior∪scope c) (cs++post))
      apply le_trans _ (le_max_right _ _)
      simpa [support,Finset.union_assoc] using ih (prior∪scope c)
  simpa [bag,width] using aux ∅

end PhysicalPnp.ClauseSyndrome.Cut
