import PhysicalPnp.RingTapeColumnsOriginals

/-! A single finite control turns a tape of positive-triple names into
the three address columns. The semantic theorem applies even to the empty
board and to repeated names in any positions. The clock covers every word. -/
namespace PhysicalPnp.RingTapeColumns
open HistoryWriter HistoryWriter.Stream RingTape
open RingTapeOrbit (Reg)
open SharingCircle (Triple)

def machine : Program Reg := seq census (seq linkPass originalPass)
def write (x : Word) := (machine.run x (zero Reg)).out

theorem writes : MachineReduction.Writes write := RingTape.writes machine

def table (F : List (Triple ℕ)) : Word :=
  let xs := F.flatMap Triple.sites
  linksAt xs 0 xs ++ originalsAt 0 F

set_option maxRecDepth 4096 in
theorem write_fields (F : List (Triple ℕ)) : write (keys (F.flatMap Triple.sites))=table F := by
  let ks := F.flatMap Triple.sites
  let b := census.run (keys ks) (zero Reg)
  let s := linkPass.run (keys ks) b
  obtain ⟨h,t⟩ := census_value ks (zero Reg)
  have h1 : s.out=b.out++linksAt ks 0 ks := linkPass_out ks b h
  have h2 := originalPass_out F s
  exact h2.trans (by rw [h1,show b.out=[] from t,List.nil_append];rfl)

end PhysicalPnp.RingTapeColumns
