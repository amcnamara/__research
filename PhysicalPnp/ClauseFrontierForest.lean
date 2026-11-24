import PhysicalPnp.ClauseFrontierCapacity

/-! Count a union of forbidden sets by removing one leaf at a time. A
candidate parent is valid when it contains every overlap of the child with
a remaining event. Counts of triples test this without naming any points.
The same compiled parent choices continue to work after further pinning. -/
namespace PhysicalPnp.ClauseFrontierForest

open scoped BigOperators

abbrev Query (ι : Type*) := List ι → ℕ

def Ear (q : Query ι) (a p : ι) (rest : List ι) : Prop :=
  ∀ j ∈ rest, q [a,j] = q [a,j,p]

def ear (q : Query ι) (a p : ι) (rest : List ι) : Bool :=
  rest.all fun j => decide (q [a,j] = q [a,j,p])

theorem ear_iff (q : Query ι) (a p : ι) (rest : List ι) : ear q a p rest = true ↔ Ear q a p rest := by
  simp [ear,Ear]

def parent (q : Query ι) (a : ι) (rest : List ι) := rest.find? (fun p => ear q a p rest)

theorem parent_spec (q : Query ι) (a p : ι) (rest : List ι) (h : parent q a rest = some p) :
    p ∈ rest ∧ Ear q a p rest := by
  have check : (fun j => ear q a j rest) p = true := List.find?_some (p := fun j => ear q a j rest) (a := p) (l := rest) h
  exact ⟨List.mem_of_find?_eq_some h,(ear_iff q a p rest).mp check⟩

theorem parent_exists (q : Query ι) (a : ι) (rest : List ι) :
    (parent q a rest).isSome = true ↔ ∃ p ∈ rest, Ear q a p rest := by
  simp [parent,List.find?_isSome,ear_iff]

structure Plan (ι : Type*) where
  links : List (ι × Option ι)
  certified : Bool

/-- A missing parent starts a separate component. Its contribution is
conservative. A certified plan has verified every nontrivial deletion. -/
def prepare (q : Query ι) : List ι → Plan ι
  | [] => ⟨[],true⟩
  | a::rest =>
    let tail := prepare q rest
    let p := parent q a rest
    ⟨(a,p)::tail.links, (rest.isEmpty || p.isSome) && tail.certified⟩

def ValidOrder (q : Query ι) : List ι → Prop
  | [] => True
  | a::rest => (rest = [] ∨ ∃ p ∈ rest, Ear q a p rest) ∧ ValidOrder q rest

theorem prepare_certified (q : Query ι) (ids : List ι) :
    (prepare q ids).certified = true ↔ ValidOrder q ids := by
  induction ids with
  | nil => simp [prepare,ValidOrder]
  | cons a rest ih => simp [prepare,ValidOrder,ih,parent_exists]

def volume (q : Query ι) : List (ι × Option ι) → ℕ
  | [] => 0
  | (a,p)::rest => volume q rest + (q [a] - p.elim 0 (fun j => q [a,j]))

variable [DecidableEq Ω]

def meet (U : Finset Ω) (sets : ι → Finset Ω) : List ι → Finset Ω
  | [] => U
  | i::rest => sets i ∩ meet U sets rest

def covered (U : Finset Ω) (sets : ι → Finset Ω) : List ι → Finset Ω
  | [] => ∅
  | i::rest => (sets i ∩ U) ∪ covered U sets rest

def actual (U : Finset Ω) (sets : ι → Finset Ω) : Query ι := fun is => (meet U sets is).card

theorem mem_covered (U : Finset Ω) (sets : ι → Finset Ω) (x : Ω) (is : List ι) :
    x ∈ covered U sets is ↔ x ∈ U ∧ ∃ j ∈ is, x ∈ sets j := by
  induction is with
  | nil => simp [covered]
  | cons i is ih => simp only [covered,Finset.mem_union,Finset.mem_inter,ih,List.mem_cons]
                    aesop

theorem ear_contains (U : Finset Ω) (sets : ι → Finset Ω) (q : Query ι)
    (exactQ : ∀ ids, q ids = actual U sets ids) (a p : ι) (rest : List ι) :
    Ear q a p rest ↔ ∀ j ∈ rest, ∀ x ∈ U, x ∈ sets a → x ∈ sets j → x ∈ sets p := by
  have pair (j : ι) : meet U sets [a,j,p] ⊆ meet U sets [a,j] := by
    intro x h
    simp only [meet,Finset.mem_inter] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  constructor
  · intro valid j mem x xu xa xj
    have card := valid j mem
    simp only [exactQ,actual] at card
    have same := Finset.eq_of_subset_of_card_le (pair j) card.le
    have member : x ∈ meet U sets [a,j] := by simp [meet,xa,xj,xu]
    rw [←same] at member
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp member).2).2).1
  · intro incl j mem
    rw [exactQ,exactQ,actual,actual]
    apply congrArg Finset.card
    apply Finset.Subset.antisymm _ (pair j)
    intro x h
    simp only [meet,Finset.mem_inter] at h ⊢
    exact ⟨h.1,h.2.1,incl j mem x h.2.2 h.1 h.2.1,h.2.2⟩

/-- Every plan gives an upper bound on the union of failures in every
subregion. A certified plan is exact on all those subregions at once. -/
theorem plan_volume (U S : Finset Ω) (sub : S ⊆ U) (sets : ι → Finset Ω)
    (q count : Query ι) (base : ∀ ids, q ids = actual U sets ids)
    (localCount : ∀ ids, count ids = actual S sets ids) (ids : List ι) :
    (covered S sets ids).card ≤ volume count (prepare q ids).links ∧
    ((prepare q ids).certified = true → (covered S sets ids).card = volume count (prepare q ids).links) := by
  induction ids with
  | nil => simp [prepare,covered,volume]
  | cons a rest ih =>
    let A := sets a ∩ S
    let V := covered S sets rest
    have prior : V.card ≤ volume count (prepare q rest).links := ih.1
    have precise : (prepare q rest).certified = true → V.card = volume count (prepare q rest).links := ih.2
    have one : count [a] = A.card := localCount _
    have union := Finset.card_union_add_card_inter A V
    have inside : (A ∩ V).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    cases e : parent q a rest with
    | none =>
      change (A ∪ V).card ≤ _ ∧ (_ → (A ∪ V).card = _)
      simp only [prepare,e,volume,Option.elim_none,Nat.sub_zero,one,Option.isSome_none,Bool.or_false,
        Bool.and_eq_true,List.isEmpty_iff]
      constructor
      · omega
      · rintro ⟨rfl,_⟩
        simp [V,prepare,covered,volume]
    | some p =>
      obtain ⟨inRest,good⟩ := parent_spec _ _ _ _ e
      have inclusion := (ear_contains U sets q base a p rest).mp good
      have same : A ∩ V = meet S sets [a,p] := by
        ext x
        constructor
        · intro h
          obtain ⟨xa,xv⟩ := Finset.mem_inter.mp h
          obtain ⟨xs,⟨j,jm,xj⟩⟩ := (mem_covered ..).mp xv
          have xA := (Finset.mem_inter.mp xa).1
          simp [meet,xA,xs,inclusion _ jm _ (sub xs) xA xj]
        · intro h
          simp only [meet,Finset.mem_inter] at h
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h.1,h.2.2⟩,
            (mem_covered ..).mpr ⟨h.2.2,p,inRest,h.2.1⟩⟩
      have overlap : count [a,p] = (A ∩ V).card := by rw [localCount,actual,same]
      change (A ∪ V).card ≤ _ ∧ (_ → (A ∪ V).card = _)
      simp only [prepare,e,volume,Option.elim_some,one,overlap,Option.isSome_some,Bool.or_true,Bool.true_and]
      exact ⟨by omega,fun certified => by have := precise certified; omega⟩

end PhysicalPnp.ClauseFrontierForest
