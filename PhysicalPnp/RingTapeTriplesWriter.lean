import PhysicalPnp.RingTapeTriplesNames
import PhysicalPnp.RingTapeSourceWriter

/-! The ordered unary triple directory is written by an ordinary polynomial
time, single-head tape machine from every original binary input. The
intermediate scan is total even if invoked on arbitrary unframed bytes. -/
namespace PhysicalPnp.RingTapeTriples
namespace Native
open LocalReferenceSpin (Formula)
open RingTape HistoryWriter.Stream

private theorem output_pass (p : Pass) (F : Formula n) (full : Full F) (b : Bank Reg) :
    ((runPass p).run (RingTapeSource.render F) b).out=
      b.out++(sections p 0 0 F).flatMap rowBytes := by
  obtain ⟨x,eq_⟩:=pass_value p F b (names_fit F full)
  exact congrArg Memory.out eq_

/-- The packed width is exactly recoverable whenever all declared ranks
occur. Without this hypothesis a headerless spelling can omit a variable. -/
theorem write_render (F : Formula n) (full : Full F) : write (RingTapeSource.render F)=bytes F := by
  let w:=RingTapeSource.render F
  let b₀:=(textProgram anchorBytes).run w (zero Reg)
  let b₁:=(runPass .extent).run w b₀
  let b₂:=dataRows.run w b₁
  let b₃:=(runPass .stages).run w b₂
  let b₄:=(runPass .pins).run w b₃
  have init : b₀.out=anchorBytes := by simp [b₀,textProgram_run,zero]
  have before : b₁.out=b₀.out := by
    simpa only [b₁,w,empty_sections,List.flatMap_nil,List.append_nil] using output_pass .extent F full b₀
  obtain ⟨x,census⟩:=pass_value .extent F b₀ (names_fit F full)
  have size_ : b₁.reg (.cell .extent)=n := by
    change (observe b₁).reg .extent=n
    rw [show observe b₁=_ from census,extent_exact F full];rfl
  have alloc : b₂.out=b₁.out++((List.range n).map dataRow).flatMap rowBytes := by
    have fit:b₁.reg (.cell .extent)≤w.length:=size_ ▸ names_fit F full
    simpa only [size_] using data_value w b₁ fit
  have stageOut : b₃.out=b₂.out++(sections .stages 0 0 F).flatMap rowBytes := output_pass _ _ full _
  have pinOut : b₄.out=b₃.out++(sections .pins 0 0 F).flatMap rowBytes := output_pass _ _ full _
  change ((runPass .gates).run w b₄).out=_
  rw [output_pass .gates F full b₄,pinOut,stageOut,alloc,before,init,bytes,layout]
  simp only [List.flatMap_append,anchors_bytes]

end Native

/-- Typed reference bytes on the actual normalized, densely packed input. -/
def raw (w : Word) : Word := bytes (WiringSATTriples.source w).formula

theorem raw_eq (w : Word) : Native.write (RingTapeSource.packedBytes w)=raw w := by
  rw [RingTapeSource.packedBytes_eq,Native.write_render _ (Native.source_full w)]
  rfl

theorem raw_writes : MachineReduction.Writes raw := by
  have eq_ : Native.write ∘ RingTapeSource.packedBytes=raw := funext raw_eq
  rw [←eq_]
  exact HistoryWriter.writes_comp RingTapeSource.packedBytes_writes Native.writes

end PhysicalPnp.RingTapeTriples
