import PhysicalPnp.TourSwitchRingDiscoveryCheck

/-! The returned layout consists entirely of public numeric tables.
Its two arrows give the possible destinations of every source. Within a
layer, iterating the relative permutation gives a canonical local lane order. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchParse (Board Matrix Directory Represents)

structure Layout (n : ℕ) where
  owner : Vector (Fin n) n
  layers : List (Fin n)
  first : Vector (Fin n) n
  second : Vector (Fin n) n
  relative : Vector (Fin n) n
  deriving Repr

def Layout.next (out : Layout n) (r : Fin n) : Fin n := out.owner.get (out.first.get r)

def Layout.members (out : Layout n) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => out.owner.get i=r)

def Layout.lanes (out : Layout n) (r : Fin n) : List (Fin n) :=
  List.iterate out.relative.get r (out.members r).card

def Layout.arrow (out : Layout n) (flag : Bool) := if flag then out.second.get else out.first.get

def snapshot {B : Board n} (D : Directory B) (start : Fin n) : Layout n :=
  ⟨D.data,order D start,Vector.ofFn B.base,Vector.ofFn (fun i => B.base (B.switch i)),Vector.ofFn B.switch⟩

def discover {B : Board n} (D : Directory B) (start : Fin n) : Option (Layout n) :=
  if validate D start then some (snapshot D start) else none

/-- All properties refer to the actual returned numeric entries and the
original adjacency matrix. Every local relative cycle is given in full,
and each arrow is a bijection from an entire layer to its successor. -/
structure Certified (A : Matrix n) (start : Fin n) (out : Layout n) : Prop where
  distinct : out.layers.Nodup
  covers : ∀ i, out.owner.get i ∈ out.layers
  roots : ∀ r ∈ out.layers, out.owner.get r=r
  order_eq : out.layers=List.iterate out.next (out.owner.get start) out.layers.length
  closes : out.next^[out.layers.length] (out.owner.get start)=out.owner.get start
  edges : ∀ i j, A i j=true ↔ j=out.first.get i ∨ j=out.second.get i
  different : ∀ i, out.first.get i ≠ out.second.get i
  relative_eq : ∀ i, out.second.get i=out.first.get (out.relative.get i)
  lanes_exact : ∀ r∈out.layers, (out.lanes r).Nodup ∧ (out.lanes r).toFinset=out.members r ∧
    out.relative.get^[(out.members r).card] r=r
  bijective : ∀ r∈out.layers, ∀ flag, Set.BijOn (out.arrow flag) (out.members r) (out.members (out.next r))

private theorem base_bij {B : Board n} (D : Directory B) (uniform : Uniform D) (r : D.Root) :
    Set.BijOn B.base (fiber D r) (fiber D (nextRoot D r)) := by
  let f := transport D uniform r
  refine ⟨fun x hx => (f ⟨x,hx⟩).property, B.base.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨a,ha⟩ := f.surjective ⟨y,hy⟩
  exact ⟨a.val,a.property,congrArg Subtype.val ha⟩

theorem certified {B : Board n} (D : Directory B) (start : Fin n) (spec : Represents B A)
    (out : Layout n) (hit : discover D start=some out) : Certified A start out := by
  unfold discover at hit
  split at hit
  next ok =>
    obtain rfl := Option.some.inj hit
    obtain ⟨uniform,perm,closed⟩ := (validate_iff D start).mp ok
    let o := snapshot D start
    have one : o.first.get=B.base := funext (fun i => by simp [o,snapshot,Vector.get])
    have two : o.second.get=fun i => B.base (B.switch i) := funext (fun i => by simp [o,snapshot,Vector.get])
    have rel : o.relative.get=B.switch := funext (fun i => by simp [o,snapshot,Vector.get])
    have own : o.owner.get=D.root := rfl
    have next : o.next=nextRoot D := by funext i; simp [Layout.next,one,own,nextRoot]
    have members (r : Fin n) : o.members r=fiber D r := rfl
    have len : o.layers.length=D.roots.length := perm.length_eq
    change Certified A start o
    refine ⟨perm.nodup_iff.mpr D.roots_nodup,fun i => ?_,fun r hr => ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact perm.mem_iff.mpr ((D.mem_roots _).mpr (D.root_root i))
    · exact (D.mem_roots _).mp (perm.mem_iff.mp hr)
    · rw [next,own,len]; rfl
    · rwa [next,own,len]
    · simpa only [one,two] using spec
    · intro i
      rw [one,two]
      exact fun eq => B.moves i (B.base.injective eq.symm)
    · intro i; rw [one,two,rel]
    · intro r hr
      have member := (mem_fiber D r r).mpr ((D.mem_roots r).mp (perm.mem_iff.mp hr))
      simpa only [Layout.lanes,rel,members] using orbit_list B.switch (fiber D r) (fiber_cycle D r) member
    · intro r hr flag
      let root : D.Root := ⟨r,List.mem_toFinset.mpr (perm.mem_iff.mp hr)⟩
      have p := base_bij D uniform root
      cases flag
      · simpa only [Layout.arrow,Bool.false_eq_true,if_false,one,members,next,root] using p
      · simpa only [Layout.arrow,if_true,two,members,next,root,Function.comp_def] using
          p.comp (fiber_cycle D r).1
  next => contradiction

theorem discover_genuine {B : Board n} (D : Directory B) (start : Fin n) (spec : Represents B A)
    {e : Fin n ≃ Vertex k s} {first second : Arrows k s} (model : Presents A e first second)
    (genuine : Genuine first second) : discover D start=some (snapshot D start) := by
  simp [discover,validate_genuine D spec model genuine start]

end PhysicalPnp.TourSwitchRingDiscovery
