import PhysicalPnp.ClauseFrontierAffineProjection

/-! The projected search has one representative per attainable pattern on the
exposed sites. Its dimension counts observable freedom even when hidden affine
coordinates admit many completions. -/
namespace PhysicalPnp.ClauseFrontierAffine

open ClauseLocalAffine

/-- Distinct parameter words give different patterns on the inspected sites. -/
theorem projected_distinct (rows : List (Scope n)) (todo : List (Fin n)) :
    let xs := span (directions rows todo)
    xs.Nodup ∧ ∀x∈xs,∀y∈xs,agrees todo x y→x=y := by
  induction todo generalizing rows with
  | nil => simp [directions,span]
  | cons i todo ih =>
    let xs := span (directions ({i}::rows) todo)
    obtain ⟨nd,separate⟩ := ih ({i}::rows)
    change xs.Nodup at nd
    change ∀x∈xs,∀y∈xs,agrees todo x y→x=y at separate
    have zeroBit (u : Data n) (h : u∈xs) := ((pin_zero ..).mp
      ((projected_basis ({i}::rows) todo).1 u h)).1
    cases e : gaussian (probeRows rows i) with
    | none =>
      simp only [directions,e]
      exact ⟨nd,fun x hx y hy eq=>separate x hx y hy (fun j h=>eq j (List.mem_cons_of_mem _ h))⟩
    | some g =>
      have sat := gaussian_sound e
      have active : g.get i=true := by
        have h := sat _ (List.mem_cons_self : ({i},true)∈probeRows rows i)
        simpa [holds] using h
      have oneBit (y : Data n) (hy : y∈xs) : (plus g y).get i=true := by simp [active,zeroBit _ hy]
      have diff {x y : Data n} (hx : x∈xs) (hy : y∈xs) : x.get i≠(plus g y).get i := by
        simp [zeroBit _ hx,oneBit _ hy]
      simp only [directions,e,span]
      change (xs++xs.map (plus g)).Nodup ∧ _
      constructor
      · apply List.nodup_append.mpr
        refine ⟨nd,nd.map (fun x y h=>by simpa using congrArg (plus g) h),?_⟩
        intro x hx hy; obtain ⟨y,h,rfl⟩ := List.mem_map.mp hy
        exact diff hx h rfl
      · intro x hx y hy same
        have eq := same i List.mem_cons_self
        have tail : agrees todo x y := fun j h=>same j (List.mem_cons_of_mem _ h)
        rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
        · exact separate x hx y hy tail
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy; exact (diff hx hv eq).elim
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx; exact (diff hy hu eq.symm).elim
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
          apply congrArg (plus g)
          exact separate u hu v hv (fun j h=>by
            have t := congrArg (fun b=>g.get j ^^ b) (tail j h)
            simpa using t)

def pattern (sites : List (Fin n)) (x : Data n) : Bits sites.length := fun j=>x.get (sites.get j)

private theorem pattern_eq (sites : List (Fin n)) (x y : Data n) :
    pattern sites x=pattern sites y ↔ agrees sites x y := by
  constructor
  · intro eq i h; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h; exact congrFun eq j
  · intro eq; exact funext (fun j=>eq _ (List.get_mem ..))

/-- The list of observable patterns is emitted without multiplicity and covers
every projection of a global solution of the homogeneous equations. -/
theorem exact_patterns (rows : List (Scope n)) (sites : List (Fin n)) :
    let patterns := (span (directions rows sites)).map (pattern sites)
    patterns.Nodup ∧ patterns.length=2^(directions rows sites).length ∧
      ∀v,v∈patterns ↔ ∃x,Kernel rows x ∧ pattern sites x=v := by
  let xs := span (directions rows sites)
  obtain ⟨nd,inj⟩ := projected_distinct rows sites
  obtain ⟨ok,cover⟩ := projected_basis rows sites
  refine ⟨?_,by simp,?_⟩
  · exact nd.map_on (fun x hx y hy h=>inj x hx y hy ((pattern_eq ..).mp h))
  · intro v; rw [List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩; exact ⟨x,ok x h,rfl⟩
    · rintro ⟨x,h,rfl⟩; obtain ⟨y,hy,same⟩ := cover x h
      exact ⟨y,hy,(pattern_eq ..).mpr same⟩

end PhysicalPnp.ClauseFrontierAffine
