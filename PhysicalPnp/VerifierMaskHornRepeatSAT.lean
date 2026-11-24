import PhysicalPnp.VerifierMaskHornRepeat
import PhysicalPnp.VerifierMaskHornPaddingCount
import PhysicalPnp.HistoryWriterReduction

/-! A native reduction that prepends one fixed tautological clause per public bit.
The raw suffix is copied verbatim. The same physical name is used throughout. -/
namespace PhysicalPnp.VerifierMaskHornRepeat

open Std.Sat
open BinarySATRaw (code clauseCode meaning)
open VerifierMaskHornPadding (block records)

def row : List BinarySATRaw.Literal := block ([] : Word)
def packet : Word := true :: clauseCode row
def pad (x : Word) : Word := pump packet x

theorem packet_length : packet.length=14 := rfl

theorem pad_length (x : Word) : (pad x).length=15*x.length := pump_length packet x

theorem writes : MachineReduction.Writes pad := writes_pump packet

/-- One fixed finite control with an explicit ordinary native clock. -/
theorem native_pad (x : Word) : ∃u≤1+(17*x.length+3)*(34*x.length+6),
    let M:=machine packet
    let c:=M.run (M.initial x []) u
    c.control=.halt true ∧ MachineReduction.Fresh M (output packet) (pad x) c := by
  obtain ⟨u,bound,run⟩:=native packet x
  refine ⟨u,?_,run⟩
  apply bound.trans_eq
  simp only [ticks,packet_length]
  ring

private theorem repeats (m : ℕ) : records (List.replicate m row)=(List.replicate m packet).flatten := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    simp only [List.replicate_succ,List.flatten_cons]
    exact congrArg (packet++·) ih

theorem pad_records (x : Word) : pad x=records (List.replicate x.length row)++x := by
  rw [repeats]; rfl

theorem pad_code (R : BinarySATRaw.Formula) : pad (code R)=code (List.replicate (code R).length row++R) := by
  rw [pad_records,VerifierMaskHornPadding.concat]

theorem parse_pad (x : Word) : HistoryCNF.parse (pad x)=
    (HistoryCNF.parse x).map (List.replicate x.length (block 0) ++ ·) := by
  rw [pad_records,VerifierMaskHornPadding.parse_records]
  simp [meaning,List.map_replicate,row,block,BinarySATRaw.value]

theorem pad_iff (x : Word) : HistoryCNF.BinarySAT (pad x) ↔ HistoryCNF.BinarySAT x := by
  have taut (a : ℕ→Bool) : CNF.eval a (List.replicate x.length (block (0:ℕ)))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    rw [(List.mem_replicate.mp hc).2]
    exact VerifierMaskHornPadding.block_eval _ _
  simp only [HistoryCNF.BinarySAT,parse_pad]
  cases h : HistoryCNF.parse x <;> simp [CNF.eval_append,taut]

theorem answer (x : Word) : HistoryCNF.binarySATLanguage (pad x)=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  simpa only [HistoryCNF.binarySATLanguage_correct] using pad_iff x

/-- The original bytes can also be recovered without parsing any name. -/
def strip (y : Word) := y.drop (14*(y.length/15))

theorem strip_pad (x : Word) : strip (pad x)=x := by
  unfold strip
  rw [pad_length]
  have len : (List.replicate x.length packet).flatten.length=14*x.length := by
    simp [List.length_flatten,packet_length,Nat.mul_comm]
  rw [Nat.mul_div_cancel_left _ (by decide : 0<15),←len]
  exact List.drop_left

theorem pad_injective : Function.Injective pad := Function.LeftInverse.injective strip_pad

theorem many (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    3^x.length≤Nat.card (VerifierProjectionLine.Fiber (pad x) true) := by
  rw [pad_records]
  simpa [List.map_replicate,row] using VerifierMaskHornPadding.many_list (List.replicate x.length 0) x yes

/-- Correctness of a native polynomial reader on this image alone suffices. -/
theorem image_iff : (∃L : Language, InP L ∧ ∀x, L (pad x)=HistoryCNF.binarySATLanguage (pad x)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨L,cost,correct⟩
    have same : L ∘ pad=HistoryCNF.binarySATLanguage := funext fun x=>(correct x).trans (answer x)
    have dec:=MachineReduction.pullback pad writes cost
    exact HistoryWriter.Reduction.raw_sat_iff.mp (same ▸ dec)
  · intro eq
    exact ⟨_,HistoryWriter.Reduction.raw_sat_iff.mpr eq,fun _=>rfl⟩

end PhysicalPnp.VerifierMaskHornRepeat
