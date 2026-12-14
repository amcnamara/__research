import PhysicalPnp.SingleRailSAT
import PhysicalPnp.BinarySATRaw

/- Run inside the archived Lake project at 6c3ed0f04041872febae2b20dc2c00b5c89150d9.
   Files contain one byte per bit, in the order written to the tape. -/

open PhysicalPnp

def exportCase (tag : String) (f : BinarySATRaw.Formula) : IO Unit := do
  let source := BinarySATRaw.code f
  let file := SingleRailSAT.file source
  IO.FS.writeBinFile (tag ++ ".source") ⟨source.toArray.map fun b => b.toNat.toUInt8⟩
  IO.FS.writeBinFile (tag ++ ".file") ⟨file.toArray.map fun b => b.toNat.toUInt8⟩
  IO.println s!"{tag} {source.length} {SingleRailSAT.stations source} {file.length}"

def emitCase (tag : String) (signs : List (List Bool)) : IO Unit :=
  exportCase tag (signs.map (List.map fun v => ([true], v)))

def main : IO Unit := do
  exportCase "eitherbit" [[([true],true),([false,true],true)]]
  emitCase "unit" [[true]]
  emitCase "unique" [[true,true],[true,true]]
  emitCase "either" [[false,true],[true,false]]
  emitCase "neither" [[false,false],[true,true]]
