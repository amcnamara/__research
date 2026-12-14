import PhysicalPnp.SingleRailSAT
import PhysicalPnp.BinarySATRaw

/- In the 6c3ed0f0 project. Packet stream equals SingleRailSAT.file by
   WiringSingleRail.Writer.chunks_eq. Use one byte per mounted bit. -/
open PhysicalPnp

private def tau (i : Nat) := i % 3 == 0

private def exampleFormula (m mode : Nat) : BinarySATRaw.Formula :=
  let edges := (List.range m).flatMap fun u => (List.range m).flatMap fun v =>
    let a := 2*u
    let b := 2*v+1
    let c := (tau a != tau b) != (mode == 2 && u == 0 && v == 0)
    [[((a+1).bits,true), ((b+1).bits,!c)], [((a+1).bits,false), ((b+1).bits,c)]]
  let pin := [(Nat.bits 1,true), (Nat.bits 1,mode != 1)]
  edges ++ [pin, pin]

def main : IO Unit := do
  for (mode,tag) in [(0,"one"),(1,"both"),(2,"none")] do
    let w := BinarySATRaw.code (exampleFormula 3 mode)
    IO.FS.writeBinFile (tag ++ ".source") ⟨w.toArray.map fun b => b.toNat.toUInt8⟩
    let n := SingleRailSAT.stations w
    let p := SingleRailSAT.program w
    IO.println s!"{tag}: {w.length} bits, {n} stations"
    IO.FS.withFile (tag ++ ".file") .write fun h => do
      for i in List.finRange n do
        let packet := WiringSingleRail.Writer.packet (SharingCircle.rot _) p i
        h.write ⟨packet.toArray.map fun b => b.toNat.toUInt8⟩
      h.write ⟨#[0]⟩
