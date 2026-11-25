import PhysicalPnp.SingleRailSAT
import PhysicalPnp.WiringSATTriplesWork
import PhysicalPnp.WiringTripleRoutingWork

/-! An indexed construction ledger for the entire binary output. It uses the
actual raw parser and packing, the metered occurrence and permutation arrays,
and the packet writer. Array lookups and station-index arithmetic use the
indexed units of the component ledgers. -/
namespace PhysicalPnp.SingleRailSAT.Work

open ClauseEnergyPolynomial (Meter)
open SharingCircle (rot Triple Order)
open WiringSATTriples (board ports)

private def writePair (p : Order m × Order m) : Meter Word :=
  WiringSingleRail.Writer.emit (rot _) (WiringSingleRail.copies p.1 p.2)

private def mount (F : List (Triple ℕ)) : Meter Word :=
  let table := WiringTripleRouting.Work.numbered F
  let result := writePair table.value
  ⟨result.value,table.work+result.work⟩

def measure (w : Word) : Meter Word :=
  let rows := WiringSATTriples.Work.measure w
  let result := mount rows.value
  ⟨result.value, rows.work + result.work + 8⟩

private theorem installed (w : Word) :
    writePair (WiringTripleRouting.rail (board w),WiringTripleRouting.copy (board w)) =
    WiringSingleRail.Writer.emit (rot _) (program w) := rfl

attribute [local irreducible] WiringSingleRail.Writer.emit WiringTripleRouting.Work.numbered
  WiringSATTriples.Work.measure WiringTripleRouting.compile WiringSATTriples.board

theorem value (w : Word) : (measure w).value = file w :=
  calc (measure w).value = (mount (WiringSATTriples.Work.measure w).value).value := rfl
       _ = (mount (board w)).value := congrArg (fun F => (mount F).value) (WiringSATTriples.Work.value w)
       _ = (writePair (WiringTripleRouting.Work.numbered (board w)).value).value := rfl
       _ = (writePair (WiringTripleRouting.rail (board w),WiringTripleRouting.copy (board w))).value :=
         congrArg (fun p => (writePair p).value) (WiringTripleRouting.Work.numbered_value (board w))
       _ = file w := congrArg Meter.value (installed w)

private theorem label_bound (w : Word) (o : WiringTripleRouting.Occ (board w).length) :
    (WiringTripleRouting.name (board w) o).size ≤ 20+3*w.length := by
  obtain ⟨i,c⟩ := o
  have small := (WiringSATTriples.board_support w (WiringTripleRouting.name (board w) (i,c))).mp
    (by
      refine ⟨(board w).get i,List.get_mem _ _,?_⟩
      fin_cases c <;> simp [WiringTripleRouting.name,WiringTripleRouting.pick,Triple.sites])
  have bits : (WiringTripleRouting.name (board w) (i,c)).size ≤
      WiringTripleRouting.name (board w) (i,c) := Nat.size_le.mpr Nat.lt_two_pow_self
  have names := (WiringSATTriples.raw_sizes w).2
  omega

/-- A fixed polynomial in the number of source bits. -/
def budget (L : ℕ) : ℕ :=
  let M := 18+2*L
  let N := 210*M
  WiringSATTriples.Work.budget L + 20000*(M+1)^2*(8*(20+3*L+1)^2+1) +
    (258*N + 17*(1+(8*N+3)*(39*N))+4) + 8

theorem bound (w : Word) : (measure w).work ≤ budget w.length := by
  have raw := WiringSATTriples.Work.bound w
  have route := (WiringTripleRouting.Work.numbered_work (board w) (20+3*w.length) (label_bound w)).trans
    (WiringTripleRouting.Work.budget_le ..)
  have rows := (WiringSATTriples.raw_sizes w).1
  have stations_ := station_bound w
  have size_ := polynomial_size w
  rw [file_eq] at size_
  have printed := WiringSingleRail.Writer.emit_work (rot _) (program w)
  have rc : (WiringTripleRouting.Work.numbered (board w)).work ≤
      20000*(18+2*w.length+1)^2*(8*(20+3*w.length+1)^2+1) := by
    apply route.trans
    gcongr
  have wc : (WiringSingleRail.Writer.emit (rot _) (program w)).work ≤
      258*(210*(18+2*w.length))+
        17*(1+(8*(210*(18+2*w.length))+3)*(39*(210*(18+2*w.length))))+4 := by
    apply printed.trans
    gcongr
  change (WiringSATTriples.Work.measure w).work+(mount (WiringSATTriples.Work.measure w).value).work+8 ≤ _
  rw [WiringSATTriples.Work.value]
  simp only [mount,WiringTripleRouting.Work.numbered_value,installed,budget]
  omega

end PhysicalPnp.SingleRailSAT.Work
