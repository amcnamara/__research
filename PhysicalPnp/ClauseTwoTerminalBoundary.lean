import PhysicalPnp.ClauseSyndromeTile
import PhysicalPnp.ClauseMatchedPairsSyndromeCore

/-! A chain of public junctions. The boundary of a subset of stages records
the junctions touched an odd number of times. All stages together leave just
the two ends. The boundary determines the subset, including for an empty chain. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal)
open scoped symmDiff

def edge (a b : Fin r) : Signal r := {a} ∆ {b}

theorem edge_two (a b : Fin r) (ne : a≠b) : (edge a b).card=2 := by
  have eq : edge a b={a,b} := by
    ext j
    by_cases h : j=a <;> simp_all [edge,Finset.mem_symmDiff]
  simp [eq,ne]

theorem splice (a b c : Fin r) : edge a b ∆ edge b c=edge a c := by
  simp [edge,symmDiff_assoc]

def boundary (s : Signal n) : Signal (n+1) :=
  s.map (Fin.castSuccEmb (n:=n)) ∆ s.map (Fin.succEmb n)

@[simp] theorem boundary_zero : boundary (∅ : Signal n)=∅ := by simp [boundary]

theorem map_add (e : Fin r ↪ Fin k) (s t : Signal r) :
    (s ∆ t).map e=s.map e ∆ t.map e := by
  simp only [Finset.map_eq_image]
  exact Finset.image_symmDiff _ _ e.injective

theorem boundary_add (s t : Signal n) : boundary (s ∆ t)=boundary s ∆ boundary t := by
  rw [boundary,map_add,map_add]
  unfold boundary
  ac_rfl

@[simp] theorem boundary_one (i : Fin n) : boundary {i}=edge i.castSucc i.succ := by
  simp [boundary,edge]

theorem boundary_null (s : Signal n) (h : boundary s=∅) : s=∅ := by
  by_contra ne
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  let m := s.min' ⟨i,hi⟩
  have hm : m∈s := Finset.min'_mem ..
  have eq : s.map (Fin.castSuccEmb (n:=n))=s.map (Fin.succEmb n) := symmDiff_eq_bot.mp h
  have mem := Finset.mem_map_of_mem (Fin.castSuccEmb (n:=n)) hm
  rw [eq] at mem
  obtain ⟨j,hj,same⟩ := Finset.mem_map.mp mem
  have lower : m.val≤j.val := Finset.min'_le _ _ hj
  have contradiction : j.val+1=m.val := congrArg Fin.val same
  omega

theorem boundary_injective : Function.Injective (boundary (n:=n)) := by
  intro s t h
  have null : boundary (s ∆ t)=∅ := by simp [boundary_add,h]
  exact symmDiff_eq_bot.mp (boundary_null _ null)

theorem boundary_all (n : ℕ) : boundary (Finset.univ : Signal n)=edge 0 (Fin.last n) := by
  ext j
  have lo : j∈(Finset.univ : Signal n).map (Fin.castSuccEmb (n:=n)) ↔ j.val<n := by
    constructor
    · intro h; obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp h; exact u.isLt
    · intro h; exact Finset.mem_map.mpr ⟨⟨j,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  have hi : j∈(Finset.univ : Signal n).map (Fin.succEmb n) ↔ 0<j.val := by
    constructor
    · intro h; obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp h; exact Nat.zero_lt_succ _
    · intro h
      refine Finset.mem_map.mpr ⟨⟨j.val-1,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      change j.val-1+1=j.val
      omega
  have first : j=0 ↔ j.val=0 := Fin.ext_iff
  have last : j=Fin.last n ↔ j.val=n := Fin.ext_iff
  simp only [boundary,edge,Finset.mem_symmDiff,lo,hi,Finset.mem_singleton,first,last]
  omega

end PhysicalPnp.ClauseTwoTerminal
