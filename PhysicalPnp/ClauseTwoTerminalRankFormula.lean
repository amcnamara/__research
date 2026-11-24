import PhysicalPnp.ClauseTwoTerminalRankSpan
import PhysicalPnp.ClauseTwoTerminalRaw

/-! The nullity of the public binary-column description counts exactly the
numeric names that occur in the original CNF. Empty clauses and unused declared
variables are allowed. The raw parser can identify different binary spellings
of the same name before the independent public panel codec runs. -/
namespace PhysicalPnp.ClauseTwoTerminal.Rank

open Std.Sat
open LocalReferenceSpin (Formula Occ allOccurrences literal literalCount)
open SpectralRawFormula (Packed pack)
open ClauseSyndrome
open ClauseSyndrome.Independent (basis)
open private occurrences_length from PhysicalPnp.LocalReferenceSpin

def usedNames (F : Formula n) : List (Fin n) :=
  ((order F).map fun k=>(literal F (address F k)).1).dedup

def occupiedClauses (F : Formula n) := mentioned (wiring F) (order F)

private theorem address_onto (F : Formula n) : Function.Surjective (address F) :=
  fun o=>List.mem_iff_get.mp (ClauseMatchedPairs.mem_occurrence F o)

theorem used_iff (F : Formula n) (i : Fin n) : i∈usedNames F ↔ ∃o : Occ F,(literal F o).1=i := by
  simp only [usedNames,List.mem_dedup,List.mem_map]
  exact ⟨fun ⟨k,_,e⟩=>⟨_,e⟩,fun ⟨o,h⟩=>by
    obtain ⟨k,rfl⟩:=address_onto F o
    exact ⟨k,List.mem_finRange _,h⟩⟩

theorem occupied_iff (F : Formula n) (j : Fin F.length) :
    j∈occupiedClauses F ↔ 0<(F.get j).length := by
  rw [occupiedClauses,mem_mentioned]
  constructor
  · rintro ⟨k,_,h⟩
    change (address F k).1=j at h
    subst j
    exact Nat.zero_lt_of_lt (address F k).2.isLt
  · intro h
    obtain ⟨k,hk⟩:=address_onto F ⟨j,⟨0,h⟩⟩
    exact ⟨k,List.mem_finRange _,congrArg Sigma.fst hk⟩

private theorem active_names (F : Formula n) :
    active (wiring F) (order F)=(usedNames F).map Fin.succ := by
  rw [usedNames,←List.dedup_map_of_injective (Fin.succ_injective _),List.map_map]
  rfl

theorem formula_rank (F : Formula n) :
    Fiber.rank (basis (panel F))=n+1+literalCount F+(occupiedClauses F).length := by
  simpa only [order,List.length_finRange,occurrences_length] using
    rank (wiring F) (order F) (List.nodup_finRange _)

theorem formula_excess (F : Formula n) : Fiber.excess (basis (panel F))=(usedNames F).length := by
  simpa only [active_names,List.length_map] using excess (wiring F) (order F) (List.nodup_finRange _)

theorem formula_labels (F : Formula n) : (basis (panel F)).length=
    n+1+(usedNames F).length+literalCount F+(occupiedClauses F).length := by
  have eq:=Fiber.rank_excess (basis (panel F))
  rw [formula_rank,formula_excess] at eq
  omega

theorem full_excess (F : Formula n) (used : ∀i,∃o : Occ F,(literal F o).1=i) :
    Fiber.excess (basis (panel F))=n := by
  rw [formula_excess,←List.toFinset_card_of_nodup (show (usedNames F).Nodup from List.nodup_dedup _)]
  have all : (usedNames F).toFinset=Finset.univ := Finset.eq_univ_of_forall fun i=>
    List.mem_toFinset.mpr ((used_iff F i).mpr (used i))
  rw [all,Finset.card_univ,Fintype.card_fin]

/-- Every packed coordinate points to a literal occurrence, also when a raw
name uses noncanonical binary digits. -/
theorem packed_used (F : CNF ℕ) (i : Fin (pack F).names.length) :
    ∃o : Occ (pack F).formula,(literal (pack F).formula o).1=i := by
  let p:=pack F
  have hit : p.names.get i∈SpectralRawFormula.occurrences F := List.mem_dedup.mp (List.get_mem p.names i)
  obtain ⟨c,hc,hl⟩:=List.mem_flatMap.mp hit
  obtain ⟨l,hl,eq⟩:=List.mem_map.mp hl
  rw [←SpectralRawFormula.restore F] at hc
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
  obtain ⟨a,ha,e⟩:=List.mem_map.mp hl
  have en : p.names.get a.1=p.names.get i := (congrArg Prod.fst e).trans eq
  have inj : Function.Injective p.names.get := List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hd
  obtain ⟨k,rfl⟩:=List.mem_iff_get.mp ha
  exact ⟨⟨j,k⟩,inj en⟩

theorem dense_excess (x : Word) (p : Packed) (parsed : SpectralRawFormula.parse x=some p) :
    Fiber.excess (basis (panel p.formula))=p.names.length := by
  obtain ⟨F,_,rfl⟩:=(SpectralRawFormula.parse_eq ..).mp parsed
  exact full_excess _ (packed_used F)

/-- The value belongs to the board decoded from the exported word. The
complete list of public observations is the only argument of `basis`. -/
theorem raw_excess (x : Word) (p : Packed) (parsed : SpectralRawFormula.parse x=some p) :
    ∃ P,Codec.parse (translate x)=some P ∧ Fiber.excess (basis P.board)=p.names.length := by
  refine ⟨publish p.formula,by simp [translate,parsed,Codec.roundtrip],?_⟩
  rw [published_board,dense_excess x p parsed]

end PhysicalPnp.ClauseTwoTerminal.Rank
