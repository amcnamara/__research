import PhysicalPnp.ClauseSyndromeIndependentTransport
import PhysicalPnp.ClauseSyndromeAxisSolver

/-! The public reader identifies the distinct nonzero columns once and solves
an axis matching instance in the recovered coordinates. When the distinct
columns are dependent, the complete grouped reader can handle that input. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open scoped symmDiff

/-- The caller already has the public column dictionary. -/
def solveWith (xs : List (Signal r)) (cs : List (Cell r)) (t : Signal r) : Option (List Choice) :=
  (targetFor xs t).bind fun u=>Axis.solve (axisCellsWith xs cs) u

def solve (cs : List (Cell r)) (t : Signal r) : Option (List Choice) :=
  let xs:=basis cs
  if check xs then solveWith xs cs t else none

private theorem with_sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (ok : solveWith (basis cs) cs t=some ks) : reading cs ks=some t := by
  obtain ⟨u,found,chosen⟩ := Option.bind_eq_some_iff.mp ok
  have yes : reading (axisCells cs) ks=some u := Axis.sound _ _ _ chosen
  rw [←replay,yes]
  exact congrArg some (target_sound _ _ _ found)

private theorem with_complete (cs : List (Cell r)) (yes : recognized cs=true) (t : Signal r) :
    (solveWith (basis cs) cs t).isSome=true ↔ t∈outputs cs := by
  cases found : coordinates cs t with
  | none=>
    change targetFor (basis cs) t=none at found
    simp [solveWith,found,outside cs t found]
  | some u=>
    change targetFor (basis cs) t=some u at found
    simp only [solveWith,found,Option.bind_some]
    exact (Axis.complete _ (aligned cs) u).trans (unique_target cs yes t u found).symm

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (ok : solve cs t=some ks) :
    reading cs ks=some t := by
  simp only [solve] at ok
  split at ok
  · exact with_sound _ _ _ ok
  · contradiction

theorem complete (cs : List (Cell r)) (yes : recognized cs=true) (t : Signal r) :
    (solve cs t).isSome=true ↔ t∈outputs cs := by
  change check (basis cs)=true at yes
  simpa [solve,yes] using with_complete cs yes t

/-- The public predicate alone selects the algorithm. A dependent input retains
all of the original witness and rejection guarantees of the general backend. -/
def withFallback (gs : List (List (Cell r))) (t : Signal r) : Option (List Choice) :=
  let cs:=gs.flatten
  let xs:=basis cs
  if check xs then solveWith xs cs t else Rails.tryBoth gs t

theorem fallback_sound (gs : List (List (Cell r))) (t : Signal r) (ks : List Choice)
    (ok : withFallback gs t=some ks) : reading gs.flatten ks=some t := by
  simp only [withFallback] at ok
  split at ok
  · exact with_sound _ _ _ ok
  · exact Rails.tryBoth_sound _ _ _ ok

theorem fallback_complete (gs : List (List (Cell r))) (t : Signal r) :
    (withFallback gs t).isSome=true ↔ t∈outputs gs.flatten := by
  simp only [withFallback]
  split
  · exact with_complete _ ‹_› _
  · exact Rails.tryBoth_complete _ _

/-- Every successful output returns the original, ordered cell choices even
after an injective change of the physical reading space. -/
theorem hidden_complete (f : Signal r→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) (cs : List (Cell r))
    (axes : Axis.Aligned cs) (t : Signal r) :
    (solve (cs.map (Tile.liftCell f)) (f t)).isSome=true ↔ t∈outputs cs := by
  rw [complete _ (hidden_axes f zero add inj cs axes),Tile.lifted_outputs f zero add,Finset.mem_image]
  exact ⟨fun ⟨u,hit,eq⟩=>inj eq ▸ hit,fun h=>⟨_,h,rfl⟩⟩

theorem outside_embedding (f : Signal r→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (cs : List (Cell r)) (t : Signal d)
    (outsideRange : ∀x,f x≠t) : solve (cs.map (Tile.liftCell f)) t=none := by
  cases eq : solve (cs.map (Tile.liftCell f)) t with
  | none=>rfl
  | some ks=>
    have legal := (reachable ..).mpr ⟨ks,sound _ _ _ eq⟩
    rw [Tile.lifted_outputs f zero add] at legal
    obtain ⟨x,_,hit⟩:=Finset.mem_image.mp legal
    exact (outsideRange x hit).elim

end PhysicalPnp.ClauseSyndrome.Independent
