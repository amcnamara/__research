import SafeFindProperRows

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

variable {o n i j k : ℕ} {a b : Strands} {f g : Formula} {s : Lineup}

theorem Free.rotated (h : Free o n a) (v : F) : Free o n (spin v a) := by
  unfold spin
  split
  · exact h
  split
  · exact ⟨h.2.2,h.1,h.2.1⟩
  · exact ⟨h.2.1,h.2.2,h.1⟩

theorem Free.flipped (h : Free o n a) (v : Bool) : Free o n (odd v a) := by
  cases v
  · exact h
  · exact ⟨h.2.1,h.1,h.2.2⟩

theorem outside {u : ℕ} (offset : o=0 ∨ o=54)
    (src : u=0 ∨ u=9 ∨ u=54 ∨ u=63) (lt : j<n) :
    Free (108*i+o) (108*n) (triple (108*j+u)) := by
  simp only [Free,Clear,triple]
  rcases offset with rfl|rfl <;> rcases src with rfl|rfl|rfl|rfl <;> omega

theorem clean_couple (le : k≤n) (sz : 3≤n) (lt : i<n) (s : Spec) :
    Clean (108*n) (couple n k i s) := by
  have a := back_lt (show 1≤n by omega) lt
  have j := back_lt le lt
  have b : swap (back n k i)<n := by unfold swap; split; omega; split <;> omega
  refine clean_append.mpr ⟨clean_panel (by omega) ?_ ?_,clean_panel (by omega) ?_ ?_⟩
  · exact Free.rotated (outside (i:=i) (o:=0) (u:=0) (by simp) (by simp) a) _
  · exact Free.rotated (Free.flipped (outside (i:=i) (o:=0) (u:=63) (by simp) (by simp) b) _) _
  · exact Free.rotated (outside (o:=54) (u:=54) (by simp) (by simp) a) _
  · exact Free.rotated (Free.flipped (outside (o:=54) (u:=9) (by simp) (by simp) lt) _) _

theorem shell_clean (le : k≤s.length) (sz : 3≤s.length) :
    Clean (108*s.length) (shell k s) := by
  intro row mem
  obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp mem
  exact clean_couple le sz (List.mem_range.mp hi) _ _ r

theorem panel_size (o : ℕ) (a b : Strands) : (panel o a b).length=90 := by
  simp [panel,List.length_append,cap,bundle,private3]

theorem shell_size (s : Lineup) (k : ℕ) : (shell k s).length=180*s.length :=
  chunk_len _ 180 (fun i => couple s.length k i (entry s i))
    (fun _ => by simp only [couple,List.length_append,panel_size])

theorem pegs_in (s : Lineup) : ∀ m∈pegs s, m.1<108*s.length := by
  intro m mem
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  simp only [peg,Strip.up]
  omega

#print axioms shell_clean
end SafeFind.Raw
