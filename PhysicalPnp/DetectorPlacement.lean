import PhysicalPnp.ClauseFrontierForestSearch

/-! A public source emits one of an explicit list of site patterns. A threshold
on the number of simultaneously installed sites gives a design problem.
On the patterns constructed from a formula, every successful design within
budget is precisely a satisfying assignment in its original signed coordinates. -/
namespace PhysicalPnp.DetectorPlacement

open Std.Sat

abbrev Site (n : ℕ) := (Fin n × Bool) ⊕ Bool
def anchor : Site n := .inr false
def beacon : Site n := .inr true
def signal (l : Fin n × Bool) : Site n := .inl l
abbrev Pattern (n : ℕ) := Finset (Site n)

def pair (i : Fin n) : Pattern n := {signal (i,false),signal (i,true)}
def row (c : CNF.Clause (Fin n)) : Pattern n := insert beacon (c.map signal).toFinset

def patterns (F : CNF (Fin n)) : List (Pattern n) :=
  {anchor} :: (List.finRange n).map pair ++ F.map row

def Hits {ι : Type*} [DecidableEq ι] (ps : List (Finset ι)) (S : Finset ι) : Prop :=
  ∀ p ∈ ps, (p ∩ S).Nonempty

def layout (x : Fin n → Bool) : Pattern n :=
  insert anchor (Finset.univ.image (fun i => signal (i,x i)))

@[simp] theorem anchor_layout (x : Fin n → Bool) : anchor ∈ layout x := Finset.mem_insert_self ..

@[simp] theorem site_layout (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    signal (i,b) ∈ layout x ↔ x i=b := by simp [layout,signal,anchor]

theorem layout_size (x : Fin n → Bool) : (layout x).card=n+1 := by
  have inj : Function.Injective (fun i : Fin n => signal (i,x i)) :=
    fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).1
  simp [layout,anchor,signal,Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin n => (Sum.inl (i,x i) : Site n)) from inj)]

theorem pair_hit (i : Fin n) (S : Pattern n) :
    (pair i ∩ S).Nonempty ↔ signal (i,false) ∈ S ∨ signal (i,true) ∈ S := by
  simp [pair,Finset.Nonempty,Finset.mem_inter,or_and_right,exists_or]

@[simp] theorem beacon_layout (x : Fin n → Bool) : beacon ∉ layout x := by simp [layout,anchor,signal,beacon]

theorem row_hit (c : CNF.Clause (Fin n)) (x : Fin n → Bool) :
    (row c ∩ layout x).Nonempty ↔ c.eval x=true := by
  have strip : row c ∩ layout x = (c.map signal).toFinset ∩ layout x := by
    ext a
    by_cases h : a=beacon
    · subst a; simp
    · simp [row,h]
  rw [strip]
  simp only [Finset.Nonempty,Finset.mem_inter,List.mem_toFinset,List.mem_map,
    CNF.Clause.eval,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨⟨i,b⟩,inRow,rfl⟩,selected⟩
    exact ⟨(i,b),inRow,(site_layout x i b).mp selected⟩
  · rintro ⟨⟨i,b⟩,inRow,hit⟩
    exact ⟨signal (i,b),⟨(i,b),inRow,rfl⟩,(site_layout x i b).mpr hit⟩

theorem hits_iff (F : CNF (Fin n)) (S : Pattern n) :
    Hits (patterns F) S ↔ anchor ∈ S ∧
      (∀ i, signal (i,false) ∈ S ∨ signal (i,true) ∈ S) ∧
      ∀ c ∈ F,(row c ∩ S).Nonempty := by
  simp only [Hits,patterns,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    List.mem_finRange,true_implies,pair_hit]
  simp [Finset.Nonempty,and_assoc]

theorem layout_iff (F : CNF (Fin n)) (x : Fin n → Bool) :
    Hits (patterns F) (layout x) ↔ F.eval x=true := by
  rw [hits_iff]
  simp only [anchor_layout,true_and,site_layout,row_hit,CNF.eval,List.all_eq_true]
  exact and_iff_right (fun i=>by cases x i <;> simp)

def value (S : Pattern n) (i : Fin n) := decide (signal (i,true) ∈ S)

theorem rigid (F : CNF (Fin n)) (S : Pattern n) (budget : S.card≤n+1)
    (hit : Hits (patterns F) S) : layout (value S)=S ∧ F.eval (value S)=true := by
  obtain ⟨anchor,meet,_⟩ := (hits_iff F S).mp hit
  have incl : layout (value S) ⊆ S := by
    intro s mem
    cases s with
    | inr t => cases t with
      | false => exact anchor
      | true => exact False.elim (beacon_layout _ mem)
    | inl l =>
      obtain ⟨i,b⟩ := l
      have selected := (site_layout (value S) i b).mp mem
      cases b with
      | true => exact of_decide_eq_true selected
      | false => exact (meet i).resolve_right (of_decide_eq_false selected)
  have eq := Finset.eq_of_subset_of_card_le incl (budget.trans_eq (layout_size _).symm)
  refine ⟨eq,(layout_iff F _).mp ?_⟩
  rw [eq]
  exact hit

theorem design_iff (F : CNF (Fin n)) :
    (∃ S : Pattern n,S.card≤n+1 ∧ Hits (patterns F) S) ↔ ∃ x,F.eval x=true := by
  constructor
  · rintro ⟨S,cap,hit⟩
    exact ⟨value S,(rigid F S cap hit).2⟩
  · rintro ⟨x,yes⟩
    exact ⟨layout x,(layout_size x).le,(layout_iff F x).mpr yes⟩

/-- The source lists patterns with multiplicity. A duplicated clause is
a second preparation outcome even if its physical bit pattern is identical. -/
theorem pattern_count (F : CNF (Fin n)) : (patterns F).length=1+n+F.length := by
  simp [patterns,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem beacon_hits (F : CNF (Fin n)) (x : Fin n→Bool) :
    Hits (patterns F) (insert beacon (layout x)) := by
  rw [hits_iff]
  refine ⟨Finset.mem_insert_of_mem (anchor_layout x),?_,?_⟩
  · intro i
    cases h : x i with
    | false => exact Or.inl (Finset.mem_insert_of_mem ((site_layout ..).2 h))
    | true => exact Or.inr (Finset.mem_insert_of_mem ((site_layout ..).2 h))
  · exact fun c _ => ⟨beacon,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩⟩

theorem optimum (F : CNF (Fin n)) :
    IsLeast {k : ℕ | ∃ S : Pattern n, S.card≤k ∧ Hits (patterns F) S}
      (if ∃ x,F.eval x=true then n+1 else n+2) := by
  have floor (S : Pattern n) (hit : Hits (patterns F) S) : n+1≤S.card := by
    by_contra! small
    have eq := (rigid F S small.le hit).1
    have sz := (congrArg Finset.card eq).symm.trans (layout_size (value S))
    omega
  by_cases sat : ∃ x,F.eval x=true
  · rw [if_pos sat]
    exact ⟨(design_iff F).mpr sat,fun _ ⟨S,cap,hit⟩ => (floor S hit).trans cap⟩
  · rw [if_neg sat]
    have x := fun _ : Fin n => false
    refine ⟨⟨insert beacon (layout x),?_,beacon_hits F x⟩,?_⟩
    · simp [layout_size,Finset.card_insert_of_not_mem]
    · intro k ⟨S,cap,hit⟩
      have tooSmall : ¬S.card≤n+1 := fun h => sat ((design_iff F).mp ⟨S,h,hit⟩)
      exact le_trans (by omega : n+2≤S.card) cap

theorem marked_sites (F : CNF (Fin n)) :
    ((patterns F).map Finset.card).sum ≤ 1+2*n+F.length+(F.map List.length).sum := by
  have size (i : Fin n) : (pair i).card=2 := by simp [pair,signal]
  have rows (G : CNF (Fin n)) : ((G.map row).map Finset.card).sum ≤ G.length+(G.map List.length).sum := by
    induction G with
    | nil => simp
    | cons c G ih =>
      have bound : (row c).card≤c.length+1 := (Finset.card_insert_le ..).trans
        (Nat.add_le_add_right (by simpa using (c.map signal).toFinset_card_le) 1)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa [patterns,List.sum_append,List.map_map,Function.comp_def,size,Nat.mul_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add_left (rows F) (1+2*n)

theorem raw_size (w : Word) (p : SpectralRawFormula.Packed) (got : SpectralRawFormula.parse w=some p) :
    (patterns p.formula).length≤2*w.length+1 ∧
    ((patterns p.formula).map Finset.card).sum≤4*w.length+1 ∧
    Fintype.card (Site p.names.length)≤2*w.length+2 := by
  have b := SpectralRawFormula.parse_budget w p got
  have sz := marked_sites p.formula
  rw [pattern_count]
  simp only [Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def passes (F : CNF (Fin n)) (S : Pattern n) : Bool :=
  decide (S.card≤n+1) && (patterns F).all (fun p => decide ((p ∩ S).Nonempty))

theorem passes_iff (F : CNF (Fin n)) (S : Pattern n) :
    passes F S=true ↔ S.card≤n+1 ∧ Hits (patterns F) S := by simp [passes,Hits]

def existsDesign (F : CNF (Fin n)) : Bool :=
  decide (0 < (Finset.univ.filter (fun S : Pattern n => passes F S)).card)

theorem exists_iff (F : CNF (Fin n)) : existsDesign F=true ↔ ∃ x,F.eval x=true := by
  rw [←design_iff]
  simp [existsDesign,Finset.card_pos,Finset.Nonempty,passes_iff]

def decides (w : Word) : Bool :=
  match SpectralRawFormula.parse w with
  | none => false
  | some p => existsDesign p.formula

theorem raw_iff (w : Word) : decides w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse w <;> simp [decides,h,exists_iff]

theorem native_iff : InP decides ↔ PEqualsNP := by
  rw [funext raw_iff]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.DetectorPlacement
