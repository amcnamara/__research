import PhysicalPnp.RingTapeScheduleSeven
import PhysicalPnp.RingTapePacketsNative
import PhysicalPnp.HistoryWriterComposition

/-! The input row order is unrestricted. The scanner enumerates candidate
station numbers in increasing order, recovers both neighbors and the inverse
rail by its own table scans, and emits the canonical single-ring CNF. -/
namespace PhysicalPnp.RingTapeSchedule
open RingTape HistoryWriter HistoryWriter.Stream
open SharingCircle (Order rot)
open WiringSingleRail (copies)

set_option maxRecDepth 8192 in
theorem run_input (e p : Order n) (order : List (Fin n)) (perm : order.Perm (List.finRange n)) :
    run (input e p order)=(List.finRange n).flatMap (fun i=>keys (numbersAt e p i)) := by
  let x:=input e p order
  let r:=w Work.target
  let c:=census.run x (zero R)
  let word (i : Fin n):=keys (numbersAt e p i)
  let I (j : ℕ) (b : Bank R) := b.reg r=j ∧ b.reg (w .count)=n ∧
    b.out=((List.finRange n).take j).flatMap word
  have cap:n≤x.length:=width_le e p order perm
  have len:order.length=n:=by simpa using perm.length_eq
  have setup:=census_value (order.map (rowAt e p)) (zero R)
  change visible c=_ at setup
  have cnt:=congrArg (fun z:Visible=>z.ext .count) setup
  have initialCount:c.reg (w .count)=n:=by simpa [visible,write,len] using cnt
  have initialOut:c.out=[]:=congrArg Visible.out setup
  have finish:=forInput_invariant r iteration (by decide) x c I (by
    simp [I,r,out_set,initialCount,initialOut]) (by
    intro j _ b hb
    obtain ⟨pos,count,out⟩:=hb
    have keep : (iteration.run x b).reg r=b.reg r := iteration.keeps x b r (by decide)
    have keepCnt : (iteration.run x b).reg (w .count)=n :=
      (iteration.keeps x b _ (by decide)).trans count
    simp only [I,at_set,ite_self,keep,pos,eq_self_iff_true,ite_true]
    have ne : w Work.count ≠ r := by decide
    rw [if_neg ne,keepCnt]
    refine ⟨by trivial,by trivial,?_⟩
    by_cases small:j<n
    · let i : Fin n:=⟨j,small⟩
      have h:=iter_yes e p order perm i b pos count
      change (iteration.run x b).out=_
      rw [h,out,List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using small)]
      simp [word,i,numbersAt]
    · have skip_ : iteration.run x b=b := by
        have k:b.reg (w .target)=j:=pos
        simp [iteration,lt_run,k,count,small,skip]
      simp only [out_set,skip_,out]
      have le:(List.finRange n).length≤j := by simp;omega
      rw [List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _))])
  obtain ⟨_,_,out⟩:=finish
  have enough : (List.finRange n).length≤x.length:=by simpa only [List.length_finRange] using cap
  rw [List.take_of_length_le enough] at out
  exact out

def itinerary (x : Word) := RingTapePackets.Binary.convert (run x)

theorem writes_itinerary : MachineReduction.Writes itinerary :=
  HistoryWriter.writes_comp writes_run RingTapePackets.Binary.writes

theorem itinerary_input (e p : Order n) (order : List (Fin n)) (perm : order.Perm (List.finRange n)) :
    itinerary (input e p order)=RingTapePackets.itinerary (rot (n*7)) (copies e p) := by
  rw [itinerary,run_input e p order perm,binary_grouped]

def output (x : Word) := RingTapePackets.expand (itinerary x)

theorem writes : MachineReduction.Writes output :=
  HistoryWriter.writes_comp writes_itinerary RingTapePackets.writes_expand

theorem output_input (e p : Order n) (order : List (Fin n)) (perm : order.Perm (List.finRange n)) :
    output (input e p order)=SharingCircle.word (rot (n*7)) (copies e p) := by
  rw [output,itinerary_input e p order perm,RingTapePackets.expand_itinerary]

end PhysicalPnp.RingTapeSchedule
