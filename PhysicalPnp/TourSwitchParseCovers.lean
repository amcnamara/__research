import PhysicalPnp.TourSwitchParseCycles

/-! A permutation using only the two listed outputs in each row must switch an
entire source orbit whenever it switches one member. This gives a reversible
description of the permitted cycle covers by subproducts of the public lists. -/
namespace PhysicalPnp.TourSwitchParse

variable {n : ℕ} {B : Board n} {A : Matrix n}

theorem Directory.product_apply (D : Directory B) (rs : List (Fin n)) (nd : rs.Nodup) (i : Fin n) :
    (rs.map D.factor).prod i = if D.root i∈rs then B.switch i else i := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih nd.2]
    by_cases hit : D.root i∈rs <;> by_cases same : D.root i=r
    · exact (nd.1 (same ▸ hit)).elim
    · simp [hit,same,nd.1,Directory.factor]
    · simp [hit,same,nd.1,Directory.factor]
    · simp [hit,same,nd.1,Directory.factor]

theorem Directory.chosen_nodup (D : Directory B) {big little : List (Fin n)}
    (hb : big.Sublist D.longSites) (hl : little.Sublist D.shortSites) : (big++little).Nodup := by
  apply (hb.nodup (D.roots_nodup.filter _)).append (hl.nodup (D.roots_nodup.filter _))
  intro i hi hj
  have different := (List.mem_filter.mp (hb.subset hi)).2
  have eq := (List.mem_filter.mp (hl.subset hj)).2
  simp_all

private theorem small_eq (D : Directory B) (ls : List (Fin n)) (h : ls.Sublist D.shortSites) :
    (ls.map (pair B)).map swapPair=ls.map D.factor := by
  rw [List.map_map]
  exact List.map_congr_left fun r hr=>(D.short_factor (h.subset hr)).symm

theorem Directory.chosen_apply (D : Directory B) {big little : List (Fin n)}
    (hb : big.Sublist D.longSites) (hl : little.Sublist D.shortSites) (i : Fin n) :
    ((big.map D.factor).prod*((little.map (pair B)).map swapPair).prod) i =
      if D.root i∈big++little then B.switch i else i := by
  rw [small_eq D _ hl,← List.prod_append,← List.map_append]
  exact D.product_apply _ (D.chosen_nodup hb hl) i

/-- Injectivity propagates a nontrivial choice forward along the switch;
finiteness propagates it in both directions throughout the orbit. -/
theorem moved_same (B : Board n) (t : Perm n) (choice : ∀i,t i=i ∨ t i=B.switch i)
    {i j : Fin n} (same : B.switch.SameCycle i j) : (t i≠i) ↔ t j≠j := by
  have advance (a : Fin n) (move : t a≠a) : t (B.switch a)≠B.switch a := by
    intro fixed
    exact B.moves a (t.injective (fixed.trans ((choice a).resolve_left move).symm))
  have along {a b : Fin n} (eq : B.switch.SameCycle a b) (move : t a≠a) : t b≠b := by
    obtain ⟨k,rfl⟩ := eq.exists_nat_pow_eq
    clear eq
    induction k with
    | zero => simpa using move
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact advance _ ih
  exact ⟨along same,along same.symm⟩

theorem Directory.subproducts_cover (D : Directory B) (spec : Represents B A)
    {big : List (Perm n)} {little : List (Fin n×Fin n)}
    (hb : big.Sublist D.large) (hl : little.Sublist D.small) :
    Cover A ((B.base*big.prod)*(little.map swapPair).prod) := by
  obtain ⟨bs,hbs,rfl⟩ := List.sublist_map_iff.mp hb
  obtain ⟨ls,hls,rfl⟩ := List.sublist_map_iff.mp hl
  intro i
  apply (spec i _).mpr
  rw [mul_assoc,Equiv.Perm.mul_apply,D.chosen_apply hbs hls]
  split <;> simp

theorem Directory.cover_iff_subproducts (D : Directory B) (spec : Represents B A) (p : Perm n) :
    Cover A p ↔ ∃ (big : List (Perm n)) (little : List (Fin n×Fin n)),
      big.Sublist D.large ∧ little.Sublist D.small ∧ p=(B.base*big.prod)*(little.map swapPair).prod := by
  constructor
  · intro hc
    let t : Perm n := p.trans B.base.symm
    have choice (i : Fin n) : t i=i ∨ t i=B.switch i := by
      rcases (spec i (p i)).mp (hc i) with e|e <;> simp [t,e]
    let use (i : Fin n) := decide (t i≠i)
    let bs := D.longSites.filter use
    let ls := D.shortSites.filter use
    have hb : bs.Sublist D.longSites := List.filter_sublist
    have hl : ls.Sublist D.shortSites := List.filter_sublist
    refine ⟨bs.map D.factor,ls.map (pair B),hb.map _,hl.map _,?_⟩
    ext i
    have same : B.switch.SameCycle i (D.root i) := (D.same ..).mpr (D.root_root i).symm
    have membership : D.root i∈bs++ls ↔ t i≠i := by
      have yes := moved_same B t choice same
      cases small : short B (D.root i) <;>
        simp [bs,ls,Directory.longSites,Directory.shortSites,use,small,←yes]
    rw [mul_assoc,Equiv.Perm.mul_apply,D.chosen_apply hb hl]
    have orig : B.base (t i)=p i := B.base.apply_symm_apply _
    by_cases h : t i=i
    · rw [if_neg (fun hm=>membership.mp hm h),←orig,h]
    · rw [if_pos (membership.mpr h),←orig,(choice i).resolve_left h]
  · rintro ⟨big,little,hb,hl,rfl⟩
    exact D.subproducts_cover spec hb hl

theorem cover_iff_subproducts (spec : Represents B A) (p : Perm n) :
    Cover A p ↔ ∃ (big : List (Perm n)) (little : List (Fin n×Fin n)),
      big.Sublist B.large ∧ little.Sublist B.small ∧ p=(B.base*big.prod)*(little.map swapPair).prod :=
  B.directory.cover_iff_subproducts spec p

end PhysicalPnp.TourSwitchParse
