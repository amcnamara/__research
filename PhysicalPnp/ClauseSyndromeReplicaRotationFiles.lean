import PhysicalPnp.ClauseSyndromeReplicaRotationFixed
import PhysicalPnp.ClauseTwoTerminalReplicaSource

/-! The cyclic fixed points also characterize successful four-pin words on
the actual replicated two-terminal files. Inspecting the first block gives
an executable occurrence-mask writer for the original binary SAT spelling. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Rotation.Files

open ClauseTwoTerminal ClauseTwoTerminal.ReplicaFiles
open private model_usable loaded from PhysicalPnp.ClauseTwoTerminalReplicaSource
open private take_clone from PhysicalPnp.ClauseSyndromeReplicaRotationFixed

/-- The public copy count and the number of parsed contacts determine the
block width on the wire. A successful pin word must survive that rotation. -/
def Locked (w : Word) (k : ℕ) (zs : List Pins.Row) : Prop :=
  ∃ P, Codec.parse w = some P ∧ Pins.Common P zs ∧ zs.rotate (P.switches.length / k) = zs

theorem emitted (P : Public) (k : ℕ) (positive : 0 < k) (zs : List Pins.Row) :
    Locked (Codec.encode (replicate P k)) k zs ↔
      Pins.Common (replicate P k) zs ∧ zs.rotate P.switches.length = zs := by
  simp [Locked,Codec.roundtrip,ReplicaFiles.slots,Nat.mul_div_cancel_left _ positive]

private theorem mark_injective : Function.Injective Pins.mark := by
  intro a b same
  exact Option.some.inj (by simpa using congrArg Pins.readRow same)

theorem rows_iff (P : Public) (k : ℕ) (odd : Odd k) (zs : List Pins.Row) :
    Locked (Codec.encode (replicate P k)) k zs ↔
      ∃ a, reading P.board a = some P.target ∧ zs = (clone k a).map Pins.mark := by
  have pos : 0 < k := by obtain ⟨j,rfl⟩ := odd; omega
  rw [emitted P k pos]
  constructor
  · rintro ⟨common,fixed⟩
    obtain ⟨ks,localOK,hit⟩ := Pins.lift (replicate P k) zs common
    have same := (Pins.local_iff zs ks).mp localOK
    have keep : move P.board ks = ks := by
      apply mark_injective.list_map
      simpa only [move,List.map_rotate,Public.board,List.length_map,←same] using fixed
    have run : reading (copies P.board k) ks = some P.target := by simpa only [board,target] using hit
    obtain ⟨a,original,repeated⟩ := (fixed_iff P.board k odd P.target ks).mp ⟨run,keep⟩
    exact ⟨a,original,same.trans (congrArg (List.map Pins.mark) repeated)⟩
  · rintro ⟨a,original,rfl⟩
    obtain ⟨run,keep⟩ := (fixed_iff P.board k odd P.target (clone k a)).mpr ⟨a,original,rfl⟩
    have hit : reading (replicate P k).board (clone k a) = some (replicate P k).target := by
      simpa only [board,target] using run
    exact ⟨(Multiplicity.asRows (replicate P k) ⟨_,hit⟩).property,by
      simpa only [move,List.map_rotate,Public.board,List.length_map] using congrArg (List.map Pins.mark) keep⟩

/-- Only the first block's four-pin records are decoded. -/
def firstRows (P : Public) (zs : List Pins.Row) : List Choice :=
  (Pins.localRead (zs.take P.switches.length)).value.getD []

theorem first_visits (P : Public) (zs : List Pins.Row) :
    (Pins.localRead (zs.take P.switches.length)).calls ≤ P.switches.length :=
  (Pins.visits P.switches (zs.take P.switches.length)).1.trans (by simp)

private theorem read_clone (P : Public) (k : ℕ) (odd : Odd k) (a : List Choice)
    (ok : reading P.board a = some P.target) : firstRows P ((clone k a).map Pins.mark) = a := by
  have pre : ((clone k a).map Pins.mark).take P.switches.length = a.map Pins.mark := by
    simpa only [List.map_take,Public.board,List.length_map] using
      congrArg (List.map Pins.mark) (take_clone P.board k odd P.target a ok)
  simp [firstRows,pre,(Pins.local_iff (a.map Pins.mark) a).mpr rfl]

def pinEquiv (P : Public) (k : ℕ) (odd : Odd k) :
    {zs // Locked (Codec.encode (replicate P k)) k zs} ≃ Tape P.board P.target where
  toFun z := ⟨firstRows P z.val,by
    obtain ⟨a,ok,same⟩ := (rows_iff P k odd _).mp z.property
    rwa [same,read_clone P k odd a ok]⟩
  invFun z := ⟨(clone k z.val).map Pins.mark,(rows_iff P k odd _).mpr ⟨_,z.property,rfl⟩⟩
  left_inv z := Subtype.ext (by
    obtain ⟨a,ok,same⟩ := (rows_iff P k odd _).mp z.property
    change (clone k (firstRows P z.val)).map Pins.mark = z.val
    rw [same,read_clone P k odd a ok])
  right_inv z := Subtype.ext (read_clone P k odd z.val z.property)

theorem file_fixed_count (x : Word) (k : ℕ) (odd : Odd k) :
    Nat.card {zs // Locked (file x k) k zs} = scale x * models x :=
  (Nat.card_congr (pinEquiv (source x) k odd)).trans ((card ..).trans (source_count x))

theorem file_fixed_iff (x : Word) (k : ℕ) (odd : Odd k) :
    (∃ zs, Locked (file x k) k zs) ↔ HistoryCNF.BinarySAT x := by
  rw [← source_verdict x,reachable]
  constructor
  · rintro ⟨zs,lock⟩
    obtain ⟨a,ok,_⟩ := (rows_iff (source x) k odd zs).mp lock
    exact ⟨a,ok⟩
  · rintro ⟨a,ok⟩
    exact ⟨_,(rows_iff (source x) k odd _).mpr ⟨a,ok,rfl⟩⟩

theorem positive_file (x : Word) (k : ℕ) (odd : Odd k) (room : 2 ≤ k) :
    Pins.Shared (file x k) ∧ 0 < volume (file x k) ∧
      ((∃ zs, Locked (file x k) k zs) ↔ HistoryCNF.BinarySAT x) :=
  ⟨file_feasible x k room,file_positive x k room,file_fixed_iff x k odd⟩

def writeMask (x : Word) (zs : List Pins.Row) : Option Word := do
  let p ← SpectralRawFormula.parse x
  let a := assignment (Balance.pad p.formula) (firstRows (source x) zs)
  ClauseMatchedPairs.Syndrome.render x p a

theorem output_mask (x : Word) (k : ℕ) (odd : Odd k) (zs : List Pins.Row)
    (lock : Locked (file x k) k zs) :
    ∃ mask, writeMask x zs = some mask ∧ BinarySATVerifier.accepts x mask = true := by
  obtain ⟨a,ok,same⟩ := (rows_iff (source x) k odd zs).mp lock
  have sat := (file_fixed_iff x k odd).mp ⟨zs,lock⟩
  obtain ⟨p,parsed,model,valid⟩ := (SpectralRawFormula.parse_sat x).mp sat
  have src := loaded x p parsed (model_usable p.formula model valid)
  have first : firstRows (source x) zs = a := by rw [same,read_clone (source x) k odd a ok]
  have panelOK : reading (panel (Balance.pad p.formula)) a = some (demand (Balance.pad p.formula)) := by
    have ready := (congrArg (fun P : Public => reading P.board a = some P.target) src).mp ok
    simpa only [published_board,published_target] using ready
  have modelOK := original_model (Balance.pad p.formula) a panelOK
  rw [Balance.eval] at modelOK
  have accepts := ClauseMatchedPairs.Syndrome.mask_accepts x p parsed _ modelOK
  exact ⟨_,by simp [writeMask,parsed,first,ClauseMatchedPairs.Syndrome.render,accepts],accepts⟩

end PhysicalPnp.ClauseSyndrome.Replica.Rotation.Files
