import PhysicalPnp.SignedGroundMedian
import Mathlib.Data.Finset.Card

/-! A finite Boolean relation closed under ternary majority is determined
by its pair projections. Repeated coordinates include unary restrictions.
The nullary projection records whether the relation has any row and is
essential for an empty set of sites. This is the usual bijunctive
characterization of Schaefer (1978), https://doi.org/10.1145/800133.804350. -/

namespace PhysicalPnp.GroundReadoutPairProjection

open SignedGroundMedian (combine middle)

variable {V : Type*}

def Closed (R : (V→Bool)→Prop) : Prop :=
  ∀ x y z, R x → R y → R z → R (combine middle x y z)

def Matches (R : (V→Bool)→Prop) (y : V→Bool) (i j : V) : Prop :=
  ∃ x, R x ∧ x i=y i ∧ x j=y j

private theorem majority_of_two : ∀ a b c d : Bool,
    (a=d ∧ b=d) ∨ (a=d ∧ c=d) ∨ (b=d ∧ c=d) → middle a b c=d := by decide

/-- Any finite set of coordinates can be matched by one accepted row.
The ambient site type may be infinite. -/
theorem match_finset (R : (V→Bool)→Prop) (closed : Closed R) (y : V→Bool)
    (inhabited : ∃ x, R x) (S : Finset V) :
    (∀ i∈S, ∀ j∈S, Matches R y i j) → ∃ x, R x ∧ ∀ i∈S, x i=y i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S smaller =>
    intro pairs
    by_cases many : 2<S.card
    · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp many
      have outside (i : V) (hi : i∈S) : ∃ x, R x ∧ ∀ j∈S.erase i, x j=y j :=
        smaller (S.erase i) (Finset.erase_ssubset hi)
          (fun k hk l hl => pairs k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl))
      obtain ⟨x,rx,hx⟩ := outside a ha
      obtain ⟨u,ru,hu⟩ := outside b hb
      obtain ⟨v,rv,hv⟩ := outside c hc
      refine ⟨combine middle x u v,closed x u v rx ru rv,?_⟩
      intro i hi
      apply majority_of_two
      by_cases ea : i=a
      · subst i
        exact Or.inr (Or.inr ⟨hu _ (Finset.mem_erase.mpr ⟨hab,hi⟩),hv _ (Finset.mem_erase.mpr ⟨hac,hi⟩)⟩)
      · have hxa := hx i (Finset.mem_erase.mpr ⟨ea,hi⟩)
        by_cases eb : i=b
        · subst i
          exact Or.inr (Or.inl ⟨hxa,hv _ (Finset.mem_erase.mpr ⟨hbc,hi⟩)⟩)
        · exact Or.inl ⟨hxa,hu _ (Finset.mem_erase.mpr ⟨eb,hi⟩)⟩
    · by_cases two : S.card=2
      · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp two
        obtain ⟨x,rx,xa,xb⟩ := pairs a (by simp) b (by simp)
        refine ⟨x,rx,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · exact xa
        · exact Finset.mem_singleton.mp h ▸ xb
      · by_cases one : S.card=1
        · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp one
          obtain ⟨x,rx,xa,_⟩ := pairs a (by simp) a (by simp)
          exact ⟨x,rx,fun _ hi => Finset.mem_singleton.mp hi ▸ xa⟩
        · obtain rfl : S=∅ := Finset.card_eq_zero.mp (by omega)
          obtain ⟨x,rx⟩ := inhabited
          exact ⟨x,rx,by simp⟩

theorem mem_iff [Finite V] (R : (V→Bool)→Prop) (closed : Closed R) (y : V→Bool) :
    R y ↔ (∃ x, R x) ∧ ∀ i j, Matches R y i j := by
  classical
  letI := Fintype.ofFinite V
  refine ⟨fun h => ⟨⟨y,h⟩,fun _ _ => ⟨y,h,rfl,rfl⟩⟩,?_⟩
  rintro ⟨existsRow,pairs⟩
  obtain ⟨x,rx,same⟩ := match_finset R closed y existsRow Finset.univ (fun i _ j _ => pairs i j)
  exact (funext fun i => same i (Finset.mem_univ i)) ▸ rx

theorem mem_iff_pairs [Finite V] [Nonempty V] (R : (V→Bool)→Prop)
    (closed : Closed R) (y : V→Bool) : R y ↔ ∀ i j, Matches R y i j := by
  rw [mem_iff R closed y]
  refine ⟨And.right,fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨x,rx,_⟩ := h i i
  exact ⟨⟨x,rx⟩,h⟩

/-- A single forbidden value-pair rejects the entire candidate row.
An empty relation is allowed and a unary obstruction may repeat a site. -/
theorem rejection_pair [Finite V] [Nonempty V] (R : (V→Bool)→Prop)
    (closed : Closed R) (y : V→Bool) (reject : ¬ R y) :
    ∃ i j : V, ∀ x, R x → x i≠y i ∨ x j≠y j := by
  classical
  by_contra! everyPair
  exact reject ((mem_iff_pairs R closed y).mpr everyPair)

theorem empty_sites [IsEmpty V] (R : (V→Bool)→Prop) (y : V→Bool) :
    R y ↔ ∃ x, R x := by
  refine ⟨fun h => ⟨y,h⟩,?_⟩
  rintro ⟨x,rx⟩
  exact Subsingleton.elim x y ▸ rx

theorem singleton_site [Subsingleton V] (R : (V→Bool)→Prop) (y : V→Bool) (i : V) :
    R y ↔ Matches R y i i := by
  refine ⟨fun h => ⟨y,h,rfl,rfl⟩,?_⟩
  rintro ⟨x,rx,h,_⟩
  have same : x=y := funext fun j => Subsingleton.elim j i ▸ h
  exact same ▸ rx

private theorem median_pair : ∀ a b c u v w : Bool,
    (middle a b c,middle u v w)=(a,u) ∨ (middle a b c,middle u v w)=(b,v) ∨
      (middle a b c,middle u v w)=(c,w) := by decide

theorem closed_iff [Finite V] (R : (V→Bool)→Prop) :
    Closed R ↔ ∀ y, R y ↔ (∃ x, R x) ∧ ∀ i j, Matches R y i j := by
  refine ⟨mem_iff R,?_⟩
  intro complete x y z rx ry rz
  apply (complete _).mpr
  refine ⟨⟨x,rx⟩,?_⟩
  intro i j
  rcases median_pair (x i) (y i) (z i) (x j) (y j) (z j) with h|h|h
  · exact ⟨x,rx,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  · exact ⟨y,ry,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  · exact ⟨z,rz,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

end PhysicalPnp.GroundReadoutPairProjection
