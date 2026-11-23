import PhysicalPnp.ClauseOccurrenceQuotient

/-! The selected equality classes survive arbitrary clause and literal ordering
and any permutation of the sites. Representatives themselves may change. -/
namespace PhysicalPnp.ClauseOccurrenceQuotient

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle
open ClauseImplicationTriangles (arc arcs linked)
open ClauseEqualityQuotient (rep quotient Agrees)
open ClauseLocalBlocks (Presentation ByScopeAffine Narrow)

private theorem arc_shape (c : CNF.Clause (Fin n)) (i j : Fin n) :
    arc c=some (i,j) ↔ c.length=2 ∧ (i,false)∈c ∧ (j,true)∈c := by
  rw [ClauseImplicationTriangles.arc_iff]
  constructor
  · rintro (rfl|rfl) <;> simp
  · rintro ⟨len,left,right⟩
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with rfl|rfl <;> rcases right with h|h <;> simp_all

private theorem arc_perm {c d : CNF.Clause (Fin n)} (p : c.Perm d) (i j : Fin n) :
    arc c=some (i,j) ↔ arc d=some (i,j) := by simp only [arc_shape,p.length_eq,p.mem_iff]

private theorem arc_rename (e : Fin n ≃ Fin m) (c : CNF.Clause (Fin n)) (i j : Fin n) :
    arc (c.relabel e)=some (e i,e j) ↔ arc c=some (i,j) := by
  have member (a : Fin n) (b : Bool) : (e a,b)∈c.relabel e ↔ (a,b)∈c := by
    constructor
    · rintro h; obtain ⟨⟨v,z⟩,hm,eq⟩ := List.mem_map.mp h
      have v' := e.injective (congrArg Prod.fst eq)
      have z' := congrArg Prod.snd eq
      change v=a at v'
      change z=b at z'
      simpa only [←v',←z'] using hm
    · intro h; exact List.mem_map.mpr ⟨_,h,rfl⟩
  rw [arc_shape,arc_shape,member,member]
  simp [CNF.Clause.relabel]

private theorem arc_lists {F G : Formula n} (rows : List.Forall₂ List.Perm F G) (i j : Fin n) :
    (i,j)∈arcs F ↔ (i,j)∈arcs G := by
  change _∈F.filterMap arc ↔ _∈G.filterMap arc
  simp only [List.mem_filterMap]
  induction rows with
  | nil => simp
  | cons entry _ ih =>
    simp only [List.exists_mem_cons_iff,arc_perm entry i j,ih]

private theorem arcs_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (i j : Fin n) : (e i,e j)∈arcs G ↔ (i,j)∈arcs F := by
  obtain ⟨H,outer,inner⟩ := p
  rw [←arc_lists inner]
  change _∈H.filterMap arc ↔ _∈F.filterMap arc
  rw [←(outer.filterMap arc).mem_iff]
  simp only [List.mem_filterMap,CNF.relabel,List.mem_map,forall_exists_index]
  constructor
  · rintro ⟨c,⟨d,hd,rfl⟩,found⟩
    exact ⟨d,hd,(arc_rename e d i j).mp found⟩
  · rintro ⟨d,hd,found⟩
    exact ⟨_,⟨d,hd,rfl⟩,(arc_rename e d i j).mpr found⟩

theorem links_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (i j : Fin n) : (e i,e j)∈linked G ↔ (i,j)∈linked F := by
  simp only [ClauseImplicationTriangles.linked_iff,arcs_presented e F G p]
  refine and_congr_right fun _=>⟨?_,?_⟩
  · rintro ⟨k,left,right⟩
    obtain ⟨u,rfl⟩ := e.surjective k
    exact ⟨u,(arcs_presented e F G p _ _).mp left,(arcs_presented e F G p _ _).mp right⟩
  · rintro ⟨u,left,right⟩
    exact ⟨e u,(arcs_presented e F G p _ _).mpr left,(arcs_presented e F G p _ _).mpr right⟩

private theorem agrees_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (x : Bits m) :
    Agrees (linked G) x ↔ Agrees (linked F) (x∘e) := by
  constructor
  · exact fun good i j h=>good _ _ ((links_presented e F G p i j).mpr h)
  · intro good i j h
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    exact good _ _ ((links_presented e F G p u v).mp h)

theorem classes_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (i j : Fin n) :
    rep (linked G) (e i)=rep (linked G) (e j) ↔ rep (linked F) i=rep (linked F) j := by
  simp only [ClauseEqualityQuotient.rep_iff]
  constructor
  · intro same x good
    let y := x∘e.symm
    have undo : y∘e=x := by funext u; simp [y]
    have lifted := (agrees_presented e F G p y).mpr (undo ▸ good)
    simpa [y] using same y lifted
  · intro same x good
    exact same (x∘e) ((agrees_presented e F G p x).mp good)

private theorem permute_after (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (q : Fin m → Fin k) :
    Presentation (Equiv.refl _) (F.relabel (q∘e)) (G.relabel q) := by
  obtain ⟨H,outer,inner⟩ := p
  refine ⟨H.relabel q,?_,?_⟩
  · change ((F.relabel (q∘e)).relabel id).Perm _
    rw [CNF.relabel_id,←CNF.relabel_relabel]
    exact outer.map (CNF.Clause.relabel q)
  · clear outer
    induction inner with
    | nil => exact .nil
    | cons h _ ih => exact .cons (h.map _) ih

/-- One distinct surviving label for every source variable. Which label is
chosen may depend on the supplied variable order. -/
def presentedData (A : Source n m) (e : Fin (sites n m) ≃ Fin k) (G : Formula k)
    (p : Presentation e (formula A) G) : Fin n ↪ Fin k where
  toFun i := rep (linked G) (e (data m i))
  inj' := by
    intro i j h
    have same := (classes_presented e (formula A) G p _ _).mp h
    simpa only [owner_data] using (class_iff A _ _).mp same

theorem labels_presented (A : Source n m) (e : Fin (sites n m) ≃ Fin k) (G : Formula k)
    (p : Presentation e (formula A) G) : rep (linked G)∘e=presentedData A e G p∘owner A := by
  funext i
  apply (classes_presented e (formula A) G p _ _).mpr
  exact (class_iff A _ _).mpr (owner_data ..).symm

theorem presented_by_scope (A : Source n m) (e : Fin (sites n m) ≃ Fin k) (G : Formula k)
    (p : Presentation e (formula A) G) (aff : ByScopeAffine (original A)) :
    Narrow (quotient (linked G) G) ∧ ByScopeAffine (quotient (linked G) G) := by
  let f := presentedData A e G p
  have perm := permute_after e (formula A) G p (rep (linked G))
  rw [labels_presented A e G p] at perm
  exact (ClauseLocalBlocks.presented (Equiv.refl _) _ _ perm
    (narrow_relabel A (f∘owner A)) (affine_relabel A f aff)).imp_right And.left

end PhysicalPnp.ClauseOccurrenceQuotient
