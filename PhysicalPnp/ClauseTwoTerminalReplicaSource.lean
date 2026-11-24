import PhysicalPnp.ClauseTwoTerminalReplicaPanel
import PhysicalPnp.ClauseTwoTerminalRankTrials
import PhysicalPnp.ClauseTwoTerminalBalancedCount

/-! Prepare a two-terminal base for every input word. Malformed files and
files with an empty clause use a fixed pair of contradictory units. All
bases have their target in the binary column span, so every requested
replica volume is positive even when the one-board answer vanishes. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles

open Std.Sat
open ClauseSyndrome
open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed)
open ClauseSpectralCompleteness (modelCount)

def usable (F : Formula n) : Bool := F.all fun c=>!c.isEmpty

theorem usable_iff (F : Formula n) : usable F=true ↔ ∀c∈F,0<c.length := by
  simp [usable,List.length_pos_iff_ne_nil]

private theorem model_usable (F : Formula n) (a : Fin n→Bool) (sat : F.eval a=true) : usable F=true := by
  apply (usable_iff F).mpr
  intro c h
  have active:=List.all_eq_true.mp sat c h
  cases c with | nil=>contradiction | cons l ls=>simp

private theorem pad_usable (F : Formula n) (ok : usable F=true) : usable (Balance.pad F)=true := by
  apply (usable_iff _).mpr; intro c h
  rcases List.mem_append.mp h with old|extra
  · exact (usable_iff F).mp ok c old
  · obtain ⟨l,_,rfl⟩:=List.mem_map.mp extra; simp [Balance.tautology]

private theorem in_span (F : Formula n) (ok : usable F=true) :
    (publish F).target∈span (columns (publish F).board) := by
  rw [published_target,published_board,←Transversal.dictionary_span,Rank.demand_iff]
  exact fun j=>(usable_iff F).mp ok _ (List.get_mem _ j)

def reject : Public := publish (Rank.repeated 0 false)

private theorem reject_count : Replica.count reject.board reject.target=0 := by decide +kernel

private theorem reject_connected : reject.target∈span (columns reject.board) :=
  in_span _ (by decide +kernel)

def fromPacked (p : Packed) : Public := if usable p.formula then publish (Balance.pad p.formula) else reject

def source (x : Word) := ((SpectralRawFormula.parse x).map fromPacked).getD reject

def file (x : Word) (k : ℕ) := Codec.encode (replicate (source x) k)

@[simp] theorem volume_file (x : Word) (k : ℕ) :
    volume (file x k)=Replica.count (Replica.copies (source x).board k) (source x).target := volume_copy ..

private theorem malformed (x : Word) (e : SpectralRawFormula.parse x=none) : source x=reject := by simp [source,e]
private theorem emptyRow (x : Word) (p : Packed) (e : SpectralRawFormula.parse x=some p)
    (h : usable p.formula=false) : source x=reject := by simp [source,e,fromPacked,h]
private theorem loaded (x : Word) (p : Packed) (e : SpectralRawFormula.parse x=some p)
    (h : usable p.formula=true) : source x=publish (Balance.pad p.formula) := by simp [source,e,fromPacked,h]

def models (x : Word) := ((SpectralRawFormula.parse x).map (fun p=>modelCount p.formula)).getD 0

def scale (x : Word) := ((SpectralRawFormula.parse x).map (fun p=>Balance.scale p.formula)).getD 1

theorem source_proper (x : Word) : (source x).proper=true := by
  cases e : SpectralRawFormula.parse x with
  | none=>exact (by simpa [source,e,reject] using published_proper (Rank.repeated 0 false))
  | some p=>cases h : usable p.formula <;> simp [source,e,fromPacked,h,reject,published_proper]

theorem source_span (x : Word) : (source x).target∈span (columns (source x).board) := by
  cases e : SpectralRawFormula.parse x with
  | none=>rw [malformed x e]; exact reject_connected
  | some p=>
    cases h : usable p.formula with
    | false=>rw [emptyRow x p e h]; exact reject_connected
    | true=>rw [loaded x p e h]; exact in_span (Balance.pad p.formula) (pad_usable _ h)

theorem models_positive (x : Word) : 0<models x ↔ HistoryCNF.BinarySAT x := by
  rw [SpectralRawFormula.parse_sat]
  cases e : SpectralRawFormula.parse x <;> simp [models,e,ClauseSpectralCompleteness.count_pos]

theorem scale_positive (x : Word) : 0<scale x := by
  cases e : SpectralRawFormula.parse x <;> simp [scale,e,Balance.scale]

theorem source_count (x : Word) : Replica.count (source x).board (source x).target=scale x*models x := by
  cases e : SpectralRawFormula.parse x with
  | none=>rw [malformed x e]; simp [scale,models,e,reject_count]
  | some p=>
    cases h : usable p.formula with
    | false=>
      have no : modelCount p.formula=0 := Nat.eq_zero_of_not_pos fun pos=>by
        obtain ⟨a,sat⟩:=(ClauseSpectralCompleteness.count_pos _).mp pos
        have yes:=model_usable _ a sat
        simp [h] at yes
      rw [emptyRow x p e h]; simp [models,scale,e,no,reject_count]
    | true=>
      have count:=Balance.uniform p.formula
      rw [common_volume] at count
      rw [loaded x p e h]
      simpa [models,scale,volume,e,Codec.roundtrip] using count

theorem source_verdict (x : Word) : (source x).target∈outputs (source x).board ↔ HistoryCNF.BinarySAT x := by
  rw [←Replica.positive,source_count,Nat.mul_pos_iff_of_pos_left (scale_positive x),models_positive]

/-- Source resources count public contacts and junction addresses. -/
theorem dimensions (x : Word) : (source x).switches.length≤2*x.length+4 ∧ (source x).width≤2*x.length+7 := by
  have fixed : reject.switches.length=4 ∧ reject.width=7 := by decide +kernel
  cases e : SpectralRawFormula.parse x with
  | none=>rw [malformed x e,fixed.1,fixed.2]; omega
  | some p=>
    cases h : usable p.formula with
    | false=>rw [emptyRow x p e h,fixed.1,fixed.2]; omega
    | true=>
      have dims:=Balance.dimensions p.formula
      have room:=SpectralRawFormula.parse_budget x p e
      have flat:=Balance.flat_size p.formula
      unfold LocalReferenceSpin.literalCount at flat
      rw [loaded x p e h]
      omega

theorem file_feasible (x : Word) (k : ℕ) (room : 2≤k) : Pins.Shared (file x k) :=
  ⟨replicate (source x) k,Codec.roundtrip _,proper _ _ (source_proper x),common_copy _ _ room (source_span x)⟩

theorem file_positive (x : Word) (k : ℕ) (room : 2≤k) : 0<volume (file x k) :=
  volume_positive (source x) k room (source_span x)

theorem file_size (x : Word) (k : ℕ) : (file x k).length≤
    3*(source x).width+2+(4*(source x).width+1)*(k*(source x).switches.length) := by
  simpa only [file,slots] using Codec.size (replicate (source x) k)

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles
