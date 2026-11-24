import PhysicalPnp.TourSwitchParseCovers

/-! Count distinct source sites used by the extracted cycles. A two-cycle
occupies two sites, and every long cycle supplies three distinct sites. -/
namespace PhysicalPnp.TourSwitchParse

variable {n : ℕ} {B : Board n}

private def seats (B : Board n) (r : Fin n) :=
  if short B r then [r,B.switch r] else [r,B.switch r,B.switch (B.switch r)]

private theorem seats_nodup (B : Board n) (r : Fin n) : (seats B r).Nodup := by
  have a := B.moves r
  have b := B.moves (B.switch r)
  by_cases h : B.switch (B.switch r)=r
  · simp [seats,short,h,Ne.symm a]
  · simp [seats,short,h,Ne.symm a,Ne.symm b,Ne.symm h]

private theorem seat_root (D : Directory B) {r i : Fin n} (hr : r∈D.roots) (h : i∈seats B r) :
    D.root i=r := by
  have eq := (D.mem_roots _).mp hr
  unfold seats at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl <;> simpa using eq
  · rcases h with rfl|rfl|rfl <;> simpa using eq

private theorem seats_size (B : Board n) (l : List (Fin n)) :
    (l.flatMap (seats B)).length =
      3*(l.filter fun i=> !short B i).length + 2*(l.filter (short B)).length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    cases hb : short B r <;> simp [seats,hb,ih] <;> omega

theorem Directory.width_bound (D : Directory B) : 3*D.large.length + 2*D.small.length ≤ n := by
  have nd : (D.roots.flatMap (seats B)).Nodup := List.nodup_flatMap.mpr
    ⟨fun r _=>seats_nodup B r,D.roots_nodup.pairwise_of_forall_ne (fun _ hr _ hs ne _ hi hj=>
      ne ((seat_root D hr hi).symm.trans (seat_root D hs hj)))⟩
  have bound := nd.length_le_card
  rw [seats_size] at bound
  simpa [Directory.large,Directory.small,Directory.longSites,Directory.shortSites] using bound

theorem width_bound (B : Board n) : 3*B.large.length + 2*B.small.length ≤ n :=
  B.directory.width_bound

theorem Directory.long_support (D : Directory B) {p : Perm n} (mem : p∈D.large) :
    p.IsCycle ∧ 3≤p.support.card := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨inroots,long⟩ := List.mem_filter.mp hr
  have rroot := (D.mem_roots _).mp inroots
  have notShort : B.switch (B.switch r)≠r := by simpa [short] using long
  have nodup := seats_nodup B r
  have sub : (seats B r).toFinset ⊆ (D.factor r).support := by
    intro j hj
    have eq := seat_root D inroots (List.mem_toFinset.mp hj)
    exact Equiv.Perm.mem_support.mpr (by simpa [Directory.factor,eq] using B.moves j)
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nodup] at card
  exact ⟨D.factor_cycle inroots,by simpa [seats,short,notShort] using card⟩

end PhysicalPnp.TourSwitchParse
