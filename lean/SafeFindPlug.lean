import SafeFindCutLoop

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

variable {s : Lineup} {w : Word} {k : ℕ}

theorem spool (pos : 0<s.length) (le : k≤s.length) (ok : Routed k s w) :
    Spool k s w := by
  let l := (List.range s.length).map fun i => arrow k s.length w i (entry s i)
  let p := (List.range s.length).map fun i => out w (back s.length k i)
  let q := (List.range s.length).map (out w)
  have ac : l.length=s.length := by simp [l]
  have eq (i) (hi : i<s.length) :
      entry l i=arrow k s.length w i (entry s i) := tab_entry _ hi
  have hi (i) (h : i<s.length) : i<l.length := by rwa [ac]
  obtain ⟨j,sz,e⟩ := turn_in le (by simp [p] : p.length=s.length)
    (by simp [q] : q.length=s.length) (by
      intro i h
      rw [tab_entry _ h,tab_entry _ (back_lt le h)])
  obtain ⟨m,len,d⟩ := turn_in pos
    (by simp [ac] : (l.map Prod.fst).length=s.length)
    (by simp [ac] : (l.map Print.next).length=s.length) (by
      intro i h
      have old := back_lt pos h
      rw [entry_map _ (hi _ h),entry_map _ (hi _ old),eq i h,eq _ old]
      rfl)
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨j,v,l,sz,⟨p,q,?_,e⟩,to_glue d,?_⟩
  · refine to_link (by simp [p]) (by simp [q]) (by simp [ac]) ?_
    intro i h
    rw [entry_map _ (hi i h),eq i h]
    dsimp [p,q]
    rw [tab_entry _ h,tab_entry _ h]
    exact ⟨(ok.2 _ h).1,rfl⟩
  · apply to_original (by rw [ac,ok.1])
    intro i h
    rw [ac] at h
    rw [eq i h]
    exact (ok.2 _ h).2

theorem routing {b : ℕ} (sp : 18*b+10 ≤ k) {rs : Matrix} (used : rs≠[]) :
    Routed k (rows k b true rs) w ↔ Body k b rs w := by
  have le : k ≤ (rows k b true rs).length := by
    rw [row_length sp]
    have := Nat.mul_le_mul_left (3*k) (List.length_pos_iff.mpr used)
    omega
  exact (Iff.intro (spool (by omega) le) (routed (by omega) le)).trans (spool_iff sp used)

#print axioms routing
end SafeFind.Raw
