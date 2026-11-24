import PhysicalPnp.ClauseMatchedPairs

/-! A contiguous public numbering of all data sites, clause starts, gate
outputs, and sensor endpoints, together with explicit record counts.
The endpoint list is duplicate-free even when the input repeats a literal
or repeats a whole clause. -/
namespace PhysicalPnp.ClauseMatchedPairs

open Std.Sat
open LocalReferenceSpin (Formula Occ Acc allOccurrences literalCount)
open private sum_clause_lengths occurrences_length from PhysicalPnp.LocalReferenceSpin

private theorem fixed_length (f : α→List β) (k : ℕ) (fixed_ : ∀a,(f a).length=k) (xs : List α) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [fixed_,ih,Nat.add_mul,Nat.add_comm]

theorem site_count (F : Formula n) : Fintype.card (Site F)=n+F.length+5*literalCount F := by
  have gs : Fintype.card (Occ F)=literalCount F := by
    simp only [Occ,Fintype.card_sigma,Fintype.card_fin,sum_clause_lengths]
  have accs : Fintype.card (LocalReferenceSpin.Acc F)=literalCount F+F.length := by
    simp [LocalReferenceSpin.Acc,Fintype.card_sigma,Finset.sum_add_distrib,sum_clause_lengths,literalCount]
  simp only [Site,Sensor,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,gs,accs]; omega

theorem record_counts (F : Formula n) :
    (compile F).equations.length=2*F.length+4*literalCount F ∧
    (compile F).sensors.length=2*literalCount F := by
  simp only [compile,List.length_append,fixed_length (pins F) 2 (fun _=>rfl),
    fixed_length (links F) 4 (fun _=>rfl),
    fixed_length (fun g : Occ F=>[pair F (g,false),pair F (g,true)]) 2 (fun _=>rfl),
    List.length_finRange,occurrences_length]
  omega

theorem arity (F : Formula n) (e : Equation (Site F)) (mem : e∈(compile F).equations) :
    e.1.length≤3 := by
  simp only [compile,List.mem_append,List.mem_flatMap] at mem
  rcases mem with ⟨c,_,h⟩|⟨g,_,h⟩
  · simp [pins] at h; rcases h with rfl|rfl <;> simp
  · simp [links] at h; rcases h with rfl|rfl|rfl|rfl <;> simp

def gatePorts (F : Formula n) (g : Occ F) :=
  [port F (g,false) false,port F (g,false) true,port F (g,true) false,port F (g,true) true]

def ports (F : Formula n) := (allOccurrences F).flatMap (gatePorts F)

def directory (F : Formula n) :=
  (List.finRange n).map (data F) ++ (List.finRange F.length).map (start F) ++
    (allOccurrences F).map (next F) ++ ports F

theorem directory_length (F : Formula n) : (directory F).length=n+F.length+5*literalCount F := by
  simp only [directory,ports,List.length_append,List.length_map,List.length_finRange,
    fixed_length (gatePorts F) 4 (fun _=>rfl),occurrences_length]; omega

theorem listed (F : Formula n) (v : Site F) : v∈directory F := by
  rcases v with i | (⟨c,j⟩ | ⟨⟨g,k⟩,d⟩)
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  · apply List.mem_append_left
    cases j using Fin.cases with
    | zero=>
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩
    | succ k=>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨⟨c,k⟩,mem_occurrence ..,rfl⟩
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr; refine ⟨g,mem_occurrence ..,?_⟩
    cases k <;> cases d <;> simp [gatePorts,port]

theorem directory_nodup (F : Formula n) : (directory F).Nodup := by
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist _).eq_of_length
  rw [←List.card_toFinset]
  have whole : (directory F).toFinset=Finset.univ := Finset.eq_univ_of_forall (fun v=>List.mem_toFinset.mpr (listed F v))
  rw [whole,Finset.card_univ,site_count,directory_length]

theorem endpoints (F : Formula n) : (compile F).sensors.flatMap (fun p=>[p.1,p.2])=ports F := by
  simp [compile,ports,List.flatMap_assoc,pair]; rfl

/-- The endpoint list of the actual output constitutes a matching. -/
theorem matching (F : Formula n) : ((compile F).sensors.flatMap (fun p=>[p.1,p.2])).Nodup := by
  rw [endpoints]; exact List.nodup_append.mp (directory_nodup F) |>.2.1

/-- Sorting or traversing the Boolean assignments is unnecessary for
numbering. Every address is located in the public finite site directory. -/
def numbering (F : Formula n) : Site F ≃ Fin (directory F).length where
  toFun v := ⟨_,List.idxOf_lt_length_iff.mpr (listed F v)⟩
  invFun := (directory F).get
  left_inv v := List.idxOf_get (List.idxOf_lt_length_iff.mpr (listed F v))
  right_inv j := Fin.ext (List.idxOf_getElem (directory_nodup F) j.val j.isLt)

end PhysicalPnp.ClauseMatchedPairs
