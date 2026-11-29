import RobustRouting

/-! Sorting tagged survivors by their original integer number implements Python's compaction. -/
namespace RobustLift

private theorem grid_lt (s a b : Nat) (ha : a<s) (hb : b<s) : a*s+b<s*s := calc
  _ < a*s+s := Nat.add_lt_add_left hb _
  _ = (a+1)*s := by simp [Nat.add_mul]
  _ ≤ s*s := Nat.mul_le_mul_right s ha

theorem neighbor_mem (s v : Nat) (hs : 0<s) (hv : v ∈ vertices s) (j : Fin 8) :
    neighbor s v j ∈ vertices s := by
  have bound := List.mem_range.mp hv
  have hx : v/s<s := (Nat.div_lt_iff_lt_mul hs).mpr bound
  have hy := Nat.mod_lt v hs
  apply List.mem_range.mpr
  unfold neighbor
  dsimp only
  split
  · apply grid_lt s _ _ _ hy
    split <;> exact Nat.mod_lt _ hs
  · apply grid_lt s _ _ hx
    split <;> exact Nat.mod_lt _ hs

private theorem glue_range (es rs : List Seam) (b : Nat) (h : ∀ e ∈ es, e.1<b)
    (init : ∀ i, i<b → rep rs i<b) : ∀ i, i<b → rep (es.foldl glue rs) i<b := by
  induction es generalizing rs with
  | nil => exact init
  | cons e es ih =>
    apply ih _ (fun q hq => h q (by simp [hq]))
    intro i hi
    change (if rep rs i=rep rs e.2 then rep rs e.1 else rep rs i)<b
    split
    · exact init _ (h e (by simp))
    · exact init i hi

private theorem representative_lt (s v : Nat) (hv : v ∈ vertices s) (c : Nat → Nat → Fin 15)
    (i : Nat) (hi : i<39) : rep ((joins s c).foldl glue []) (39*v+i)<39*(s*s) := by
  have vm := List.mem_range.mp hv
  apply glue_range
  · intro e he
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    have vx := List.mem_range.mp hx
    let y := neighbor s x j
    have lo : min x y≤x := Nat.min_le_left _ _
    have cap := (colorPin (c (min x y) (max x y))).isLt
    change 39*min x y+_ < 39*(s*s)
    omega
  · intro _ h; exact h
  · omega

private def below (F : Formula n) : Cell n → Prop
  | .gate (g,_) i => g ∈ gates F ∧ i<15
  | .hub k p => k ∈ wires F ∧ p<39*(side F k*side F k)

private theorem hub_below (F : Formula n) (c : Colors n) (h : Hub n) (hh : h ∈ hubs F)
    (i : Nat) (hi : i<39) : below F (rawHub F c h i) := by
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hh
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact ⟨hk,representative_lt _ _ hv _ i hi⟩

private theorem below_roster (F : Formula n) (c : Colors n) (t : Cell n) (ht : t ∈ roster F c) :
    below F t := by
  have hm := (roster_mem F c t).mp ht
  rcases List.mem_append.mp hm with h|h
  · obtain ⟨o,ho,entry⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp entry
    unfold rawGate; split
    · exact hub_below F c _ (placed_mem F _ ho) _ (hubPin o.2).isLt
    · obtain ⟨g,hg,occ⟩ := List.mem_flatMap.mp ho
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp occ
      exact ⟨hg,List.mem_range.mp hi⟩
  · obtain ⟨v,hv,entry⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp entry
    exact hub_below F c v hv _ (List.mem_range.mp hi)

private def before [BEq α] (xs : List α) (w : α → Nat) (a : α) := total w (xs.take (xs.idxOf a))

private theorem prefix_intervals [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) (w : α → Nat)
    (a b : α) (ha : a ∈ xs) (hb : b ∈ xs) (diff : a≠b) :
    before xs w a+w a≤before xs w b ∨ before xs w b+w b≤before xs w a := by
  induction xs with
  | nil => cases ha
  | cons t xs ih =>
    have skip (u : α) (h : t≠u) : before (t::xs) w u=w t+before xs w u := by
      simp [before,List.idxOf_cons,cond_eq_if,beq_iff_eq,h,total]
    by_cases ta : t=a
    · subst t; rw [skip b diff]
      apply Or.inl; simp [before,total]
    · rw [skip a ta]
      by_cases tb : t=b
      · subst t; apply Or.inr; simp [before,total]
      · rw [skip b tb]
        have ih' := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ta)) ((List.mem_cons.mp hb).resolve_left (Ne.symm tb))
        omega

/-- Distinct surviving fiber classes have distinct original integer numbers on every input. -/
theorem original_injective (F : Formula n) (c : Colors n) (a b : Cell n) (ha : a ∈ roster F c)
    (hb : b ∈ roster F c) (eq : original F a=original F b) : a=b := by
  have ba := below_roster F c a ha
  have bb := below_roster F c b hb
  cases a with
  | gate o i =>
    rcases o with ⟨g,m⟩
    obtain ⟨hg,hi⟩ := ba
    have ga := List.idxOf_lt_length hg
    have ma := m.isLt
    cases b with
    | gate p j =>
      rcases p with ⟨f,k⟩
      obtain ⟨hf,hj⟩ := bb
      have mk := k.isLt
      simp only [original] at eq
      have rank : (gates F).idxOf g=(gates F).idxOf f := by omega
      have same := congrArg (fun l : Nat => (gates F)[l]?) rank
      have gf := Option.some.inj ((idx_recovers _ g hg).symm.trans (same.trans (idx_recovers _ f hf)))
      subst f
      have km : m=k := Fin.ext (by omega)
      subst k; have ij : i=j := by omega
      subst j; rfl
    | hub k p => simp only [original] at eq; omega
  | hub k p =>
    obtain ⟨hk,hp⟩ := ba
    cases b with
    | gate o j =>
      rcases o with ⟨g,m⟩
      obtain ⟨hg,hj⟩ := bb
      have ga := List.idxOf_lt_length hg
      have ma := m.isLt
      simp only [original] at eq; omega
    | hub t q =>
      obtain ⟨ht,hq⟩ := bb
      let weight := fun k => side F k*side F k
      change 90*(gates F).length+39*before (wires F) weight k+p=
        90*(gates F).length+39*before (wires F) weight t+q at eq
      by_cases diff : k=t
      · subst t; have pq : p=q := by omega
        subst q; rfl
      · have order := prefix_intervals (wires F) weight k t hk ht diff
        change p<39*weight k at hp
        change q<39*weight t at hq
        omega

end RobustLift
