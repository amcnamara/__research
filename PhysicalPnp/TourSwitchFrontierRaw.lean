import PhysicalPnp.TourSwitchFrontierTours
import PhysicalPnp.TourSwitchRawBranch

/-! Each recovered orbit is one group. The order can be any permutation of
the public directory's roots. All legal cycle covers occur among the group's
Boolean words. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchParse (Board Directory Represents Cover)
open TourSwitchBasis (follow dot)

variable {n : ℕ} {B : Board (n+1)}

def rootGroup (D : Directory B) (r : Fin (n+1)) : Group n :=
  ⟨((List.finRange (n+1)).filter (fun i=>D.root i==r)).map
    (fun i=>(i,B.base i,B.base (B.switch i)))⟩

def groups (D : Directory B) (order : List (Fin (n+1))) := order.map (rootGroup D)

def fixedGroups (D : Directory B) (order : List (Fin (n+1))) (bits : Fin (n+1)→Bool) :=
  order.map (fun r=>(rootGroup D r,bits r))

def selected (D : Directory B) (bits : Fin (n+1)→Bool) : Equiv.Perm (Fin (n+1)) :=
  B.base * ((D.roots.filter bits).map D.factor).prod

theorem selected_apply (D : Directory B) (bits : Fin (n+1)→Bool) (i : Fin (n+1)) :
    selected D bits i = B.base (if bits (D.root i) then B.switch i else i) := by
  rw [selected,Equiv.Perm.mul_apply,D.product_apply _ (D.roots_nodup.filter _)]
  simp [D.mem_roots]

theorem rootGroup_mem (D : Directory B) (r : Fin (n+1)) (e : Row n) :
    e∈(rootGroup D r).rows ↔ ∃i,D.root i=r ∧ e=(i,B.base i,B.base (B.switch i)) := by
  simp only [rootGroup,List.mem_map,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq]
  constructor <;> rintro ⟨i,h,e⟩ <;> exact ⟨i,h,e.symm⟩

theorem rootGroup_size (D : Directory B) (r : Fin (n+1)) : (rootGroup D r).rows.length≤n+1 := by
  simpa [rootGroup] using List.length_filter_le (fun i=>D.root i==r) (List.finRange (n+1))

theorem groups_size (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots) :
    (groups D order).length≤n+1 := by
  rw [groups,List.length_map,ord.length_eq]
  simpa [TourSwitchParse.Directory.roots] using
    List.length_filter_le (fun i=>D.root i==i) (List.finRange (n+1))

theorem fixed_realizes (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots)
    (bits : Fin (n+1)→Bool) : Realizes (fixedGroups D order bits) (selected D bits) := by
  intro i j
  rw [selected_apply]
  constructor
  · rintro ⟨_,hz,e,he,src,dst⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,root,rfl⟩ := (rootGroup_mem D r e).mp he
    change a=i at src
    subst i
    subst r
    cases h : bits (D.root a) <;> simpa [target,h] using dst.symm
  · rintro rfl
    have hr : D.root i∈order := ord.mem_iff.mpr ((D.mem_roots _).mpr (D.root_root _))
    refine ⟨_,List.mem_map_of_mem (f:=fun r=>(rootGroup D r,bits r)) hr,
      (i,B.base i,B.base (B.switch i)),(rootGroup_mem ..).mpr ⟨i,rfl,rfl⟩,rfl,?_⟩
    cases h : bits (D.root i) <;> simp [target,h]

open Classical in
theorem fixed_tour (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots)
    (bits : Fin (n+1)→Bool) :
    (follow (unit _) (layers (groups D order)) (order.map bits)).map (dot (unit _)) =
      some (if (selected D bits).IsCycleOn Set.univ then (1 : ZMod 2) else 0) := by
  let read (gs : List (Group n)) (fs : List Bool) := (follow (unit _) (layers gs) fs).map (dot (unit _))
  have lhs : (fixedGroups D order bits).map Prod.fst=groups D order := by
    rw [fixedGroups,List.map_map]; rfl
  have rhs : (fixedGroups D order bits).map Prod.snd=order.map bits := by
    rw [fixedGroups,List.map_map]; rfl
  have h : read ((fixedGroups D order bits).map Prod.fst) ((fixedGroups D order bits).map Prod.snd)=_ :=
    tour _ _ (fixed_realizes D order ord bits)
  rwa [lhs,rhs] at h

theorem cover_iff_selected (D : Directory B) {A : TourSwitchParse.Matrix (n+1)} (rep : Represents B A)
    (p : Equiv.Perm (Fin (n+1))) : Cover A p ↔ ∃bits,p=selected D bits := by
  constructor
  · intro cov
    obtain ⟨big,little,hbig,hlittle,eq⟩ := (D.cover_iff_subproducts rep p).mp cov
    obtain ⟨rs,hrs,rfl⟩ := List.sublist_map_iff.mp hbig
    obtain ⟨ts,hts,rfl⟩ := List.sublist_map_iff.mp hlittle
    refine ⟨fun r=>decide (r∈rs++ts),?_⟩
    ext i
    rw [eq,mul_assoc,Equiv.Perm.mul_apply,D.chosen_apply hrs hts,selected_apply]
    simp
  · rintro ⟨bits,rfl⟩ i
    rw [selected_apply]
    apply (rep ..).mpr
    cases bits (D.root i) <;> simp

private theorem flags_of_map (order : List (Fin v)) (nd : order.Nodup) (flags : List Bool)
    (len : flags.length=order.length) : ∃bits : Fin v→Bool,order.map bits=flags := by
  induction order generalizing flags with
  | nil => exact ⟨fun _=>false,by simpa using (List.length_eq_zero_iff.mp len).symm⟩
  | cons r rs ih =>
    obtain ⟨notin,good⟩ := List.nodup_cons.mp nd
    cases flags with
    | nil => simp at len
    | cons b bs =>
      obtain ⟨bits,ok⟩ := ih good bs (Nat.succ.inj len)
      refine ⟨Function.update bits r b,?_⟩
      simp only [List.map_cons,Function.update_self,List.cons.injEq,true_and,←ok]
      exact List.map_congr_left fun t ht=>Function.update_of_ne (fun (e : t=r)=>notin (e ▸ ht)) _ _

@[simp] theorem layersFrom_length (d : ℕ) (past : Region n) (gs : List (Group n)) :
    (layersFrom d past gs).length=gs.length := by
  induction gs generalizing past with
  | nil => rfl
  | cons g gs ih => simp [layersFrom,ih]

/-- The operands come from the parsed raw graph. The order names only the
groups. Every switch bit remains a free input to the dense linear program. -/
theorem raw_iff (word : Word) (found : TourSwitchParse.parse (n+1) word=some B)
    (order : List (Fin (n+1))) (ord : order.Perm B.directory.roots) :
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (n+1) word) ↔
      ∃flags,(follow (unit _) (layers (groups B.directory order)) flags).map (dot (unit _))=some 1 := by
  let D:=B.directory
  have rep:=TourSwitchParse.parse_spec _ word B found
  constructor
  · rintro ⟨p,cov,cycle⟩
    obtain ⟨bits,rfl⟩ := (cover_iff_selected D rep p).mp cov
    exact ⟨order.map bits,by simpa [cycle] using fixed_tour D order ord bits⟩
  · rintro ⟨flags,ok⟩
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp ok
    have len : flags.length=order.length := by
      simpa [layers,groups] using TourSwitchBasis.follow_length hv
    obtain ⟨bits,rfl⟩ := flags_of_map order (ord.nodup_iff.mpr D.roots_nodup) flags len
    refine ⟨selected D bits,(cover_iff_selected D rep _).mpr ⟨bits,rfl⟩,?_⟩
    by_contra no
    have zero := fixed_tour D order ord bits
    rw [if_neg no] at zero
    exact zero_ne_one (Option.some.inj (zero.symm.trans ok))

end PhysicalPnp.TourSwitchFrontier
