import PhysicalPnp.ClauseSyndromeIndependent
import PhysicalPnp.ClauseSyndromeAxis
import PhysicalPnp.ClauseSyndromeTile

/-! One label is assigned to each distinct nonzero column. Replaying the same
physical choices commutes with returning to the original readings, for every
board, including ones with dependencies. Matching is applied on the labels. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open scoped symmDiff

def label (xs : List (Signal r)) (v : Signal r) : Signal xs.length :=
  if h : v∈xs then {⟨xs.idxOf v,List.idxOf_lt_length_iff.mpr h⟩} else ∅

theorem label_small (xs : List (Signal r)) (v : Signal r) : (label xs v).card≤1 := by
  unfold label; split <;> simp

theorem mix_label (xs : List (Signal r)) (v : Signal r) (covered : v=∅ ∨ v∈xs) :
    mix xs (label xs v)=v := by
  unfold label
  split
  · rw [mix_singleton,List.idxOf_get]
  · rw [mix_zero]; exact (covered.resolve_right ‹_›).symm

def axisCellsWith (xs : List (Signal r)) (cs : List (Cell r)) : List (Cell xs.length) :=
  cs.map (Tile.liftCell (label xs))

def axisCells (cs : List (Cell r)) := axisCellsWith (basis cs) cs

theorem aligned (cs : List (Cell r)) : Axis.Aligned (axisCells cs) := by
  rintro c h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  exact ⟨label_small ..,label_small ..⟩

theorem roundtrip (cs : List (Cell r)) : (axisCells cs).map (Tile.liftCell (mix (basis cs)))=cs := by
  unfold axisCells axisCellsWith
  rw [List.map_map]
  apply Eq.trans _ (List.map_id (l:=cs))
  apply List.map_congr_left
  intro c hc
  have known (v : Signal r) (m : v∈columns cs) : mix (basis cs) (label (basis cs) v)=v := by
    apply mix_label
    by_cases h : v=∅
    · exact Or.inl h
    · exact Or.inr ((mem_basis ..).mpr ⟨m,h⟩)
  have left := known c.left (List.mem_flatMap.mpr ⟨c,hc,by simp⟩)
  have right := known c.right (List.mem_flatMap.mpr ⟨c,hc,by simp⟩)
  cases c
  simpa [Tile.liftCell,Function.comp_def] using And.intro left right

theorem map_reading (f : Signal r→Signal d) (zero : f ∅=∅) (add : ∀ a b,f (a ∆ b)=f a ∆ f b)
    (cs : List (Cell r)) (ks : List Choice) :
    reading (cs.map (Tile.liftCell f)) ks=(reading cs ks).map f := by
  induction cs generalizing ks with
  | nil=>cases ks <;> simp [reading,zero]
  | cons c cs ih=>
    cases ks with
    | nil=>rfl
    | cons k ks=>
      simp only [List.map_cons,reading,ih,Option.map_map]
      congr 1
      funext s
      simp only [Function.comp_apply,add]
      cases k <;> simp [Cell.read,Tile.liftCell,zero]

/-- The ordered cell choices themselves survive the change of columns. -/
theorem replay (cs : List (Cell r)) (ks : List Choice) :
    (reading (axisCells cs) ks).map (mix (basis cs))=reading cs ks := by
  rw [←map_reading _ (mix_zero _) (mix_add _),roundtrip]

theorem image_outputs (cs : List (Cell r)) :
    outputs cs=(outputs (axisCells cs)).image (mix (basis cs)) := by
  rw [←Tile.lifted_outputs _ (mix_zero _) (mix_add _),roundtrip]

theorem fiber_iff (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃u : Signal (basis cs).length,mix (basis cs) u=t ∧ u∈outputs (axisCells cs) := by
  rw [image_outputs,Finset.mem_image]
  simp only [and_comm]

theorem fiber_matching (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃u : Signal (basis cs).length,mix (basis cs) u=t ∧ Axis.Represents (axisCells cs) u := by
  simp only [fiber_iff cs t,←Axis.matching_iff _ (aligned cs)]

def targetFor (xs : List (Signal r)) (t : Signal r) : Option (Signal xs.length) :=
  (Rails.chooseBits xs t).value.map (positions xs.length)

def coordinates (cs : List (Cell r)) (t : Signal r) := targetFor (basis cs) t

theorem target_sound (xs : List (Signal r)) (t : Signal r) (u : Signal xs.length)
    (found : targetFor xs t=some u) : mix xs u=t := by
  obtain ⟨bs,yes,rfl⟩ := Option.map_eq_some_iff.mp found
  exact mix_read _ _ _ (Rails.bits_sound _ _ _ yes)

theorem target_possible (xs : List (Signal r)) (t : Signal r) :
    (targetFor xs t).isSome=true ↔ t∈span xs := by simp [targetFor,Rails.possible]

theorem mix_range (xs : List (Signal r)) (t : Signal r) :
    (∃ u,mix xs u=t) ↔ t∈span xs := by
  constructor
  · rintro ⟨u,rfl⟩; exact mix_mem ..
  · intro h
    obtain ⟨u,yes⟩ := Option.isSome_iff_exists.mp ((target_possible ..).mpr h)
    exact ⟨u,target_sound _ _ _ yes⟩

theorem outside (cs : List (Cell r)) (t : Signal r) (out : coordinates cs t=none) : t∉outputs cs := by
  rintro h
  obtain ⟨u,hu,_⟩ := (fiber_iff ..).mp h
  have seen := (target_possible (basis cs) t).mpr ((mix_range ..).mp ⟨u,hu⟩)
  change (coordinates cs t).isSome=true at seen
  simp [out] at seen

theorem unique_target (cs : List (Cell r)) (yes : recognized cs=true) (t : Signal r)
    (u : Signal (basis cs).length) (seen : coordinates cs t=some u) :
    t∈outputs cs ↔ u∈outputs (axisCells cs) := by
  have hu:=target_sound _ _ _ seen
  constructor
  · intro hit
    obtain ⟨v,hv,legal⟩ := (fiber_iff ..).mp hit
    exact mix_injective _ ((check_iff _).mp yes) (hv.trans hu.symm) ▸ legal
  · intro hit; exact (fiber_iff ..).mpr ⟨u,hu,hit⟩

end PhysicalPnp.ClauseSyndrome.Independent
