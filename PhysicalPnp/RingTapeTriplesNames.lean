import PhysicalPnp.RingTapeTriplesPasses

/-! The packed parser uses every allocated name. The first scan therefore
recovers exactly the original number of variables, without a size header. -/
namespace PhysicalPnp.RingTapeTriples.Native
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open RingTape HistoryWriter.Stream
open private data_safe from PhysicalPnp.RingTapeTriplesMachine

def Full (F : Formula n) := ∀i : Fin n,∃c∈F,∃b,(i,b)∈c

theorem packed_full (F : CNF ℕ) : Full (SpectralRawFormula.pack F).formula := by
  intro i
  let p := SpectralRawFormula.pack F
  let keys := p.names
  have hm : keys.get i∈SpectralRawFormula.occurrences F := List.mem_dedup.mp (keys.get_mem i)
  obtain ⟨c,hc,member⟩ := List.mem_flatMap.mp hm
  obtain ⟨l,hl,hn⟩ := List.mem_map.mp member
  have restored : c∈p.formula.relabel keys.get := by rwa [SpectralRawFormula.restore]
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp restored
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  have same : v.1=i := (List.nodup_iff_injective_get.mp (show keys.Nodup from List.nodup_dedup _)) hn
  exact ⟨d,hd,v.2,by simpa only [←same] using hv⟩

theorem source_full (w : Word) : Full (WiringSATTriples.source w).formula := by
  rcases WiringSATTriples.source_cases w with h|h
  · rw [h]
    change Full ([[(0,true)],[(0,false)]] : Formula 1)
    intro i;fin_cases i
    exact ⟨[(0,true)],by decide,true,by decide⟩
  · obtain ⟨F,_,eq_⟩:=(SpectralRawFormula.parse_eq ..).mp h
    rw [←eq_];exact packed_full F

private theorem row_extent_le (c : CNF.Clause (Fin n)) (h k : ℕ) :
    extentRow .extent h c≤k ↔ h≤k ∧ ∀l∈c,l.1.val+1≤k := by
  induction c generalizing h with
  | nil=>simp [extentRow]
  | cons l c ih=>
    change extentRow .extent (max h (l.1.val+1)) c≤k ↔ _
    rw [ih,max_le_iff,List.forall_mem_cons,and_assoc]

theorem extent_le (F : Formula n) (h k : ℕ) :
    extentForm .extent h F≤k ↔ h≤k ∧ ∀c∈F,∀l∈c,l.1.val+1≤k := by
  induction F generalizing h with
  | nil=>simp [extentForm]
  | cons c F ih=>
    change extentForm .extent (extentRow .extent h c) F≤k ↔ _
    rw [ih,row_extent_le,List.forall_mem_cons,and_assoc]

theorem extent_exact (F : Formula n) (full : Full F) : extentForm .extent 0 F=n := by
  apply Nat.le_antisymm
  · exact (extent_le F 0 n).mpr ⟨Nat.zero_le _,fun _ _ l _=>l.1.isLt⟩
  · by_contra! small
    let i : Fin n := ⟨extentForm .extent 0 F,small⟩
    obtain ⟨c,hc,b,hb⟩:=full i
    have bound := ((extent_le F 0 _).mp (Nat.le_refl _)).2 c hc (i,b) hb
    exact (Nat.not_succ_le_self _) bound

private theorem part_le (f : α→List β) (xs : List α) (i : α) (hi : i∈xs) :
    (f i).length≤(xs.flatMap f).length := by
  induction xs with
  | nil=>exact False.elim (List.not_mem_nil hi)
  | cons v vs ih=>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hi with rfl|hh
    · omega
    · have := ih hh;omega

theorem names_fit (F : Formula n) (full : Full F) : n≤(RingTapeSource.render F).length := by
  apply le_trans (le_of_eq (extent_exact F full).symm)
  apply (extent_le F 0 _).mpr
  refine ⟨Nat.zero_le _,?_⟩
  intro c hc l hl
  have inside := part_le literalBytes c l hl
  have row := part_le rowInput F c hc
  rw [render_input,List.length_append]
  simp only [literalBytes,rowInput,RingTapeSource.unary,List.length_cons,List.length_append,
    List.length_replicate,List.length_singleton] at inside row
  omega

private theorem variable_value (w : Word) (s : Bank Reg) :
    (variableRow Reg.read (by decide)).run w s=
      ⟨Function.update s.reg .scratch w.length,
        s.out++rowBytes (dataRow (min w.length (s.reg .read)))⟩ := by
  change (textProgram (RingTapeSource.unary 1)).run w ((unaryField Reg.read .scratch (by decide) 12 4).run w
    ((unaryField Reg.read .scratch (by decide) 12 5).run w s))=_
  rw [unaryField_run,unaryField_run,textProgram_run]
  simp [rowBytes,dataRow,List.append_assoc,Function.update_of_ne]

theorem data_value (w : Word) (b : Bank Reg) (fit : b.reg (.cell .extent)≤w.length) :
    (dataRows.run w b).out=b.out++((List.range (b.reg (.cell .extent))).map dataRow).flatMap rowBytes := by
  let h:=b.reg (.cell .extent)
  let I (j : ℕ) (s : Bank Reg) := s.reg .read=j ∧ s.reg (.cell .extent)=h ∧
    s.out=b.out++((List.range (min j h)).map dataRow).flatMap rowBytes
  have all_ : I w.length (dataRows.run w b) := by
    apply forInput_invariant .read dataBody data_safe w b I
    · simp [I,h,HistoryWriter.Stream.set,Function.update_of_ne]
    · intro j hj s st
      obtain ⟨cur,cap,printed⟩:=st
      have test : (view w s .read).right (some (.cell .extent))=decide (j<h) := by
        simp [view,at_,cur,cap]
      by_cases more : j<h
      · simp only [I,dataBody,branch,test,decide_eq_true more,if_true,variable_value,HistoryWriter.Stream.set,
          Function.update_self,Function.update_of_ne (by decide : Reg.cell .extent≠.read),
          Function.update_of_ne (by decide : Reg.cell .extent≠.scratch),
          Function.update_of_ne (by decide : Reg.read≠.scratch),cur,cap,printed,
          Nat.min_eq_right hj.le,Nat.min_eq_left more.le,Nat.min_eq_left (Nat.succ_le_of_lt more),
          List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
          and_self]
      · simp [I,dataBody,branch,test,more,skip,HistoryWriter.Stream.set,cur,cap,printed,
          Function.update_of_ne,Nat.min_eq_right (Nat.le_of_not_gt more),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt more))]
  simpa [h,Nat.min_eq_right fit] using all_.2.2

end PhysicalPnp.RingTapeTriples.Native
