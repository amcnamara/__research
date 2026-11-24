import PhysicalPnp.ClauseSyndromePivot

/-! Test whether allowing the fourth (physically prohibited) setting in each
cell of a small block adds any parity reading modulo earlier free columns.
The test searches only the block and carries a concrete local witness. -/
namespace PhysicalPnp.ClauseSyndrome

open scoped symmDiff

def options : List Choice := [.off,.left,.right]

@[simp] theorem in_options (k : Choice) : k∈options := by cases k <;> simp [options]

def menu : List (Cell r) → List (Signal r × List Choice)
  | []=>[(∅,[])]
  | c::cs=>
    let rest := menu cs
    options.flatMap (fun k => rest.map (fun p=>(c.read k ∆ p.1,k::p.2)))

theorem menu_iff (cs : List (Cell r)) (t : Signal r) (ks : List Choice) :
    (t,ks)∈menu cs ↔ reading cs ks=some t := by
  induction cs generalizing t ks with
  | nil=>cases ks <;> simp [menu,reading,eq_comm]
  | cons c cs ih=>
    cases ks with
    | nil=>simp [menu,reading]
    | cons k ks=>
      constructor
      · intro h
        obtain ⟨u,_,pair⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨v,tail⟩,prior,eq⟩ := List.mem_map.mp pair
        obtain ⟨e,key,rest⟩ : c.read u ∆ v=t ∧ u=k ∧ tail=ks := by simpa using eq
        subst k; subst ks; subst t
        simp [reading,(ih _ _).mp prior]
      · intro h
        obtain ⟨v,ok,eq⟩ := Option.map_eq_some_iff.mp h
        exact List.mem_flatMap.mpr ⟨k,in_options _,List.mem_map.mpr ⟨(v,ks),(ih _ _).mpr ok,by simp [eq]⟩⟩

@[simp] theorem menu_length (cs : List (Cell r)) : (menu cs).length=3^cs.length := by
  induction cs with
  | nil=>simp [menu]
  | cons c cs ih=>simp [menu,options,ih,pow_succ]; omega

def relaxed : List (Signal r) → List (Signal r)
  | []=>[∅]
  | a::xs=>let tail := relaxed xs; tail ++ tail.map (fun s=>a ∆ s)

theorem relaxed_iff (xs : List (Signal r)) (t : Signal r) : t∈relaxed xs ↔ t∈span xs := by
  induction xs generalizing t with
  | nil=>simp [relaxed,span]
  | cons a xs ih=>
    simp only [relaxed,List.mem_append,List.mem_map,ih,mem_span_cons]
    apply or_congr_right
    constructor
    · rintro ⟨v,h,e⟩; simpa [←e] using h
    · intro h; exact ⟨_,h,by simp⟩

@[simp] theorem relaxed_length (xs : List (Signal r)) : (relaxed xs).length=2^xs.length := by
  induction xs with
  | nil=>simp [relaxed]
  | cons a xs ih=>simp [relaxed,ih,pow_succ]; omega

/-- Search a materialized table, testing compatibility modulo earlier columns. -/
def lookup (prev : List (Signal r)) (rows : List (Signal r × List Choice)) (target : Signal r) :=
  rows.find? (fun p=>gauss prev (p.1 ∆ target))

theorem lookup_iff (prev : List (Signal r)) (cs : List (Cell r)) (s : Signal r) :
    (lookup prev (menu cs) s).isSome=true ↔ ∃u∈outputs cs,u ∆ s∈span prev := by
  rw [lookup,List.find?_isSome]
  constructor
  · rintro ⟨⟨u,ks⟩,h,ok⟩
    exact ⟨u,(reachable cs u).mpr ⟨ks,(menu_iff ..).mp h⟩,(gauss_iff ..).mp ok⟩
  · rintro ⟨u,h,ok⟩
    obtain ⟨ks,eq⟩:=(reachable cs u).mp h
    exact ⟨(u,ks),(menu_iff ..).mpr eq,(gauss_iff ..).mpr ok⟩

theorem lookup_sound (prev : List (Signal r)) (cs : List (Cell r)) (s : Signal r)
    (p : Signal r × List Choice) (found : lookup prev (menu cs) s=some p) :
    reading cs p.2=some p.1 ∧ p.1 ∆ s∈span prev :=
  ⟨(menu_iff cs p.1 p.2).mp (List.mem_of_find?_eq_some found),
    (gauss_iff ..).mp (List.find?_some (p:=fun u : Signal r × List Choice=>gauss prev (u.1 ∆ s)) found)⟩

def promotes (prev : List (Signal r)) (cs : List (Cell r)) :=
  let rows := menu cs
  (relaxed (columns cs)).all (fun s=>(lookup prev rows s).isSome)

theorem promotes_iff (prev : List (Signal r)) (cs : List (Cell r)) :
    promotes prev cs=true ↔ ∀s∈span (columns cs),∃u∈outputs cs,u ∆ s∈span prev := by
  simp only [promotes,List.all_eq_true,relaxed_iff,lookup_iff]

theorem empty_context (cs : List (Cell r)) :
    promotes [] cs=true ↔ span (columns cs)⊆outputs cs := by
  rw [promotes_iff]
  constructor
  · intro h s possible
    obtain ⟨u,ok,zero⟩ := h s possible
    have eq : u=s := by simpa [span,Finset.symmDiff_eq_empty] using zero
    exact eq ▸ ok
  · intro sub s h
    exact ⟨s,sub h,by simp [span]⟩

/-- All targets in the enlarged span admit a legal block reading with a
remainder in the previous span, exactly when the local test succeeds. -/
theorem absorbs (prev : List (Signal r)) (cs : List (Cell r)) (good : promotes prev cs=true)
    (t : Signal r) (feasible : t∈span (columns cs++prev)) : (lookup prev (menu cs) t).isSome=true := by
  obtain ⟨a,ha,rest⟩ := (span_split ..).mp feasible
  obtain ⟨u,allowed,agree⟩ := (promotes_iff ..).mp good a ha
  apply (lookup_iff ..).mpr
  have both := span_add prev _ _ agree rest
  exact ⟨u,allowed,by simpa only [symmDiff_assoc,symmDiff_symmDiff_cancel_left] using both⟩

end PhysicalPnp.ClauseSyndrome
