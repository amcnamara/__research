import PhysicalPnp.BalancedCoverSource
import PhysicalPnp.SingleRailSAT

/-! The ordinary binary input and public station directory for duplicate positive
literals. Packing preserves both copies of every literal and allocates a single
original variable. -/

namespace PhysicalPnp.BalancedCoverRaw

open Std.Sat (CNF)
open BalancedCoverSource (clause clauses neg)
open WiringSATTriples
open SharingCircle (Triple)
open SpectralRawFormula (Packed)
open private row slot from PhysicalPnp.SpectralRawFormula
open private labelEquiv from PhysicalPnp.WiringSATTriplesLayout

def raw (k : ℕ) : Word := HistoryCNF.serialize (clauses k)

def packed (k : ℕ) : Packed := ⟨[0],clauses k⟩

def namedRow : CNF.Clause ℕ := [(0,true),(0,true)]
def named (k : ℕ) : CNF ℕ := List.replicate (k+1) namedRow

theorem parsed_names (k : ℕ) : HistoryCNF.parse (raw k)=some (named k) := by
  simp [raw,HistoryCNF.parse_serialize,clauses,clause,CNF.relabel,CNF.Clause.relabel,named,namedRow]

private theorem occurrences (m : ℕ) :
    SpectralRawFormula.occurrences (List.replicate m namedRow)=List.replicate (2*m) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    change 0::0::SpectralRawFormula.occurrences (List.replicate m namedRow)=_
    rw [ih,show 2*(m+1)=2*m+1+1 by omega]
    rfl

theorem names (k : ℕ) : SpectralRawFormula.names (named k)=[0] := by
  rw [SpectralRawFormula.names,named,occurrences,List.replicate_dedup (by omega)]

private theorem pack_named (k : ℕ) : SpectralRawFormula.pack (named k)=packed k := by
  unfold SpectralRawFormula.pack
  rw [names]
  apply congrArg (fun F : CNF (Fin 1) => Packed.mk [0] F)
  simp only [named,List.map_replicate,clauses]
  rfl

theorem parsed (k : ℕ) : SpectralRawFormula.parse (raw k)=some (packed k) := by
  rw [SpectralRawFormula.parse,parsed_names]
  exact congrArg some (pack_named k)

theorem raw_source (k : ℕ) : source (raw k)=packed k := by
  have proper : []∉(packed k).formula := by simp [packed,clauses,clause]
  simp [source,parsed,clean,proper]

theorem raw_names (k : ℕ) : (source (raw k)).names=[0] := by rw [raw_source]; rfl

theorem raw_sat (k : ℕ) : HistoryCNF.BinarySAT (raw k) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨fun _ => true,BalancedCoverSource.eval_eq _ _⟩

theorem raw_length (k : ℕ) : (raw k).length=8*(k+1)+1 := by
  rw [raw,SerializedCNFSize.exact_size]
  simp [SerializedCNFSize.length,SerializedCNFSize.body,SerializedCNFSize.digits,
    clauses,clause,Nat.mul_comm,Nat.add_comm]

theorem literals (k : ℕ) : LocalReferenceSpin.literalCount (clauses k)=2*(k+1) := by
  simp [LocalReferenceSpin.literalCount,clauses,clause,Nat.mul_comm]

def label (k : ℕ) (s : Site (clauses k)) : ℕ := (numbering (clauses k) s).val
def raw_neg (k : ℕ) : ℕ := label k (neg k)

theorem label_injective (k : ℕ) : Function.Injective (label k) :=
  Fin.val_injective.comp (numbering (clauses k)).injective

private theorem dense_irrel (F : WiringResidue.Wiring V) (d₁ d₂ : DecidableEq V) :
    @dense V d₁ F = @dense V d₂ F := congrArg (fun d => @dense V d F) (Subsingleton.elim d₁ d₂)

private def publicBoard (p : Packed) := dense (compile p.formula)

theorem raw_dense (k : ℕ) : board (raw k)=dense (compile (clauses k)) := by
  calc
    board (raw k) = publicBoard (source (raw k)) := by unfold board publicBoard; apply dense_irrel
    _ = publicBoard (packed k) := congrArg publicBoard (raw_source k)
    _ = dense (compile (clauses k)) := by unfold publicBoard; apply dense_irrel

theorem raw_numbered (k : ℕ) :
    board (raw k)=(numbered (clauses k)).map (WiringResidue.move Fin.val) :=
  (raw_dense k).trans (dense_eq _)

private theorem label_map [DecidableEq V] (F : WiringResidue.Wiring V) (used : ∀v,v∈directory F) :
    dense F=F.map (WiringResidue.move (fun v => (labelEquiv F used v).val)) := rfl

private theorem label_program (F : LocalReferenceSpin.Formula n) :
    dense (compile F)=(compile F).map (WiringResidue.move (fun v => (numbering F v).val)) := by
  exact (dense_irrel _ _ _).trans (label_map _ (listed F))

theorem raw_board (k : ℕ) :
    board (raw k)=(compile (clauses k)).map (WiringResidue.move (label k)) :=
  (raw_dense k).trans (label_program _)

theorem raw_rows (k : ℕ) : (board (raw k)).length=4+11*(k+1) := by
  rw [raw_dense,dense,List.length_map,rows_count,literals]
  simp [clauses]
  omega

theorem raw_ports (k : ℕ) : ports (raw k)=6+12*(k+1) := by
  rw [ports_exact,raw_source]
  change 4+2*1+2*(clauses k).length+5*LocalReferenceSpin.literalCount (clauses k)=_
  rw [literals]
  simp [clauses]
  omega

theorem raw_stations (k : ℕ) : SingleRailSAT.stations (raw k)=210*(4+11*(k+1)) := by
  rw [SingleRailSAT.stations,raw_rows]
  omega

end PhysicalPnp.BalancedCoverRaw
