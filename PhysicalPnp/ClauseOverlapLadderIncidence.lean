import PhysicalPnp.ClauseOverlapLadderShape

/-! The halves share precisely their declared separators. Even a census of
signed occurrences, separately for every site, is blind to both sign programs. -/
namespace PhysicalPnp.ClauseOverlapLadder

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open private row_ports from PhysicalPnp.ClauseOverlapLadderShape

def Appears (F : Formula n) (i : Fin n) := ∃ c∈F, i∈c.map Prod.fst

private theorem appears_compile (gs : List (Group n)) (i : Fin n) :
    Appears (compile gs) i ↔ ∃ g∈gs,i∈g.ports := by
  constructor
  · rintro ⟨c,mem,hi⟩
    obtain ⟨g,mg,mc⟩ := List.mem_flatMap.mp mem
    exact ⟨g,mg,(row_ports g mc) ▸ hi⟩
  · rintro ⟨g,mg,hi⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨g,mg,(List.mem_cons_self : g.row false false∈g.emit)⟩,hi⟩

theorem half_sites (side : Bool) (a : Word b) (j : Fin (count b)) :
    Appears (half side a) j ↔ (∃ i, j=separator i) ∨ (∃ h, j=index b (inlet side h)) := by
  rw [half,appears_compile]
  have locks (i : Fin (b+1)) (bit : Bool) (m : j∈(lock side i bit).ports) :
      ∃ h, j=index b (inlet side h) := by
    simp only [lock,Group.ports,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  have edgeMem (i : Fin b) : edge side i (a i) ∈ halfGroups side a := by simp [halfGroups]
  have lockMem : lock (b:=b) side 0 false ∈ halfGroups side a := List.mem_cons_self
  constructor
  · rintro ⟨g,mg,m⟩
    simp only [halfGroups,List.mem_cons,List.mem_append,List.mem_map,List.mem_finRange,
      true_and,List.not_mem_nil,or_false] at mg
    rcases mg with rfl|⟨i,rfl⟩|rfl
    · exact Or.inr (locks _ _ m)
    · simp only [edge,Group.ports,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨_,rfl⟩
    · exact Or.inr (locks _ _ m)
  · rintro (⟨i,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,edgeMem i,by simp [edge,Group.ports]⟩
    · rcases h with node'|k
      · cases node' using Fin.cases with
        | zero => exact ⟨_,lockMem,by simp [lock,Group.ports,node]⟩
        | succ i => exact ⟨_,edgeMem i,by simp [edge,Group.ports,node]⟩
      · fin_cases k <;> exact ⟨_,lockMem,by simp [lock,Group.ports,pad]⟩

theorem shared_sites (a d : Word b) (j : Fin (count b)) :
    Appears (half false a) j ∧ Appears (half true d) j ↔ ∃ i, j=separator i := by
  simp only [half_sites]
  constructor
  · rintro ⟨hit|⟨h,rfl⟩,l⟩
    · exact hit
    · rcases l with hit|⟨k,impossible⟩
      · exact hit
      · simp [inlet] at impossible
  · exact fun hit=>⟨Or.inl hit,Or.inl hit⟩

private def tally (q : Fin n × Bool) (g : Group n) := g.emit.flatten.count q

private theorem edge_tally (q : Fin (count b) × Bool) (side : Bool) (i : Fin b) (rhs : Bool) :
    tally q (edge side i rhs) = tally q (edge side i false) := by
  cases rhs with
  | false => rfl
  | true =>
    simp only [tally,Group.emit,Group.row,edge,Rule.output,next,Bool.not_false,Bool.not_true,
      Bool.xor_false,Bool.xor_true,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.count_cons,List.count_nil]
    omega

private theorem count_compile (q : Fin n × Bool) (gs : List (Group n)) :
    (compile gs).flatten.count q = (gs.map (tally q)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (g.emit ++ compile gs).flatten.count q = _
    simp only [List.flatten_append,List.count_append,ih,List.map_cons,List.sum_cons,tally]

/-- On any particular wire, the number of positive occurrences and the number
of negative occurrences are both exactly independent of all sign choices. -/
theorem matched_signed_counts (a d a' d' : Word b) (q : Fin (count b) × Bool) :
    (formula a d).flatten.count q = (formula a' d').flatten.count q := by
  simp only [formula,count_compile,groups,halfGroups,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,edge_tally]

theorem matched_literal_multiset (a d a' d' : Word b) :
    (formula a d).flatten.Perm (formula a' d').flatten := by
  apply List.perm_iff_count.mpr
  rw [lawful_beq_subsingleton (instBEqOfDecidableEq : BEq (Fin (count b) × Bool)) instBEqProd]
  exact matched_signed_counts a d a' d'

end PhysicalPnp.ClauseOverlapLadder
