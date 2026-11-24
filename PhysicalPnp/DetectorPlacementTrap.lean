import PhysicalPnp.DetectorPlacementCooling

/-! Single-coordinate updates on real installations. Starting from the
beacon and one sign for each variable, an unsuccessful assignment cannot
change a single legal site without missing at least one additional pulse. -/
namespace PhysicalPnp.DetectorPlacement.Trap

open Std.Sat DetectorPlacementMeasurement Cooling

def toggle {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :=
  if i∈S then S.erase i else insert i S

noncomputable def energy (F : CNF (Fin n)) (S : Pattern n) : ℝ := (loss F S : ℝ)/(padded F).length

private theorem positive_miss {ι : Type*} [DecidableEq ι] (ps : List (Finset ι))
    (S p : Finset ι) (mem : p∈ps) (apart : Disjoint p S) : 1≤missed ps S := by
  by_contra! small
  have eq : missed ps S=0 := by omega
  exact Finset.disjoint_left.mp apart
    (Finset.mem_inter.mp ((missed_zero_iff ps S).mp eq p mem).choose_spec).1
    (Finset.mem_inter.mp ((missed_zero_iff ps S).mp eq p mem).choose_spec).2

private def tailRows (F : CNF (Fin n)) :=
  ((List.finRange n).map pair ++ F.map row) ++ List.replicate (2^seedBits F - (patterns F).length) filler

private theorem extra (F : CNF (Fin n)) (S : Pattern n) (dark : anchor ∉ S) (p : Pattern n)
    (mem : p∈tailRows F) (apart : Disjoint p S) : 2≤loss F S := by
  have first : Disjoint ({anchor} : Pattern n) S := by simp [dark]
  have decompose : padded F = {anchor} :: tailRows F := by simp [tailRows,padded,patterns,List.append_assoc]
  have extraMiss := positive_miss (tailRows F) S p mem apart
  have a : loss F S=missed (tailRows F) S+1 := by simp [loss,decompose,missed,first]
  omega

theorem delete_loss (F : CNF (Fin n)) (x : Fin n→Bool) (bad : F.eval x=false)
    (a : Site n) (aIn : a∈spare x) : 2≤loss F ((spare x).erase a) := by
  let S := (spare x).erase a
  have dark : anchor∉S := fun h=> (by simp [spare,anchor,beacon,signal] : anchor∉spare x)
    (Finset.mem_of_mem_erase h)
  rcases a with ⟨i,b⟩|b
  · have chosen : x i=b := by simpa [spare,signal,beacon] using aIn
    apply extra F S dark (pair i) (by simp [tailRows])
    apply Finset.disjoint_left.mpr
    intro site inPair inS
    have unchanged := Finset.mem_of_mem_erase inS
    rcases Finset.mem_insert.mp inPair with eq|only
    · subst site
      have f : x i=false := by simpa [spare,signal,beacon] using unchanged
      subst b
      exact (Finset.ne_of_mem_erase inS) (by simp [f,signal])
    · have eq := Finset.mem_singleton.mp only
      subst site
      have t : x i=true := by simpa [spare,signal,beacon] using unchanged
      subst b
      exact (Finset.ne_of_mem_erase inS) (by simp [t,signal])
  · cases b with
    | false => simp [spare,beacon,signal] at aIn
    | true =>
      obtain ⟨c,inF,failed⟩ : ∃ c ∈ F,c.eval x=false := by simpa [CNF.eval,List.all_eq_false] using bad
      apply extra F S dark (row c) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,inF,rfl⟩)))
      have sub : S⊆layout x := by
        intro s h
        have old := Finset.mem_of_mem_erase h
        rcases Finset.mem_insert.mp old with eq|selected
        · exact False.elim ((Finset.ne_of_mem_erase h) eq)
        · exact Finset.mem_insert_of_mem selected
      apply Finset.disjoint_left.mpr
      intro s inRow observed
      have witnessed := (row_hit c x).mp ⟨s,Finset.mem_inter.mpr ⟨inRow,sub observed⟩⟩
      rw [failed] at witnessed
      contradiction

theorem step_increases (F : CNF (Fin n)) (x : Fin n→Bool) (bad : F.eval x=false)
    (a : Site n) (valid : (toggle (spare x) a).card≤n+1) :
    loss F (spare x)+1 ≤ loss F (toggle (spare x) a) := by
  rw [loss,spare_misses]
  by_cases inS : a∈spare x
  · simpa only [toggle,if_pos inS] using delete_loss F x bad a inS
  · simp [toggle,inS,spare_size] at valid

theorem activation (F : CNF (Fin n)) (x : Fin n→Bool) (bad : F.eval x=false)
    (i : Site n) (valid : (toggle (spare x) i).card≤n+1) :
    1/((padded F).length : ℝ) ≤ energy F (toggle (spare x) i) - energy F (spare x) := by
  have step : (loss F (spare x):ℝ)+1≤loss F (toggle (spare x) i) := by
    exact_mod_cast step_increases F x bad i valid
  rw [energy,energy,←sub_div]
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

end PhysicalPnp.DetectorPlacement.Trap
