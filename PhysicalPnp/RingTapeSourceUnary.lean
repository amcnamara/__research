import PhysicalPnp.RingTapeSourceFind

/-! For each current literal emit exactly one unary digit for every preceding
distinct name in the parser's packed directory. Equal names are charged only at
their final occurrence, even when their bit spellings have different lengths. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape BinarySATGrammar

private def selected (w : Word) (v u j : ℕ) : Word :=
  let tail := ((events .top w).drop (j+1)).filterMap Event.key
  if u∉tail ∧ v∈tail then [true] else []

private def writeBoth := seq (findLater false) (seq (findLater true)
  (ifFlag (acc false) skip (ifFlag (acc true) (emit true) skip)))

private theorem both_out (w : Word) (s : Bank Reg) (z : s.reg .zero=0) :
    (writeBoth.run w s).out=s.out++selected w (remaining w (s.reg (.ptr .outer)+1))
      (remaining w (s.reg (.ptr .candidate)+1)) (s.reg (.ptr .candidate)) := by
  let c:=(findLater false).run w s
  let d:=(findLater true).run w c
  have oz : c.reg .zero=0 := (find_zero ..).trans z
  have dz : d.reg .zero=0 := (find_zero ..).trans oz
  have keepO : c.reg (.ptr .outer)=s.reg (.ptr .outer) := find_ptr _ _ (by decide) _ _
  have keepC : c.reg (.ptr .candidate)=s.reg (.ptr .candidate) := find_ptr _ _ (by decide) _ _
  have keepAcc : d.reg (acc false)=c.reg (acc false) := find_other true w c
  obtain ⟨ca,outC⟩ := findLater_correct false w s z
  obtain ⟨da,outD⟩ := findLater_correct true w c oz
  change (0<c.reg (acc false) ↔ Later _ _ _ _) at ca
  change (0<d.reg (acc true) ↔ Later _ _ _ _) at da
  simp only [refPort,keepO,keepC] at ca da
  have co : d.out=s.out := outD.trans outC
  have hasC := (keepAcc ▸ ca : 0<d.reg (acc false) ↔ _)
  rw [←later_iff] at hasC da
  change ((ifFlag (acc false) skip (ifFlag (acc true) (emit true) skip)).run w d).out=_
  rw [ifFlag_run _ _ _ _ _ dz,ifFlag_run _ _ _ _ _ dz]
  by_cases last : 0<d.reg (acc false)
  · simp [last,skip,selected,hasC.mp last,co]
  · have x := mt hasC.mpr last
    by_cases later : 0<d.reg (acc true)
    · simp [last,later,emit,push,selected,da.mp later,x,co]
    · simp [last,later,skip,selected,mt da.mpr later,x,co]

def mark := seq (classify .candidate signSlot) (ifFlag .flag writeBoth skip)

theorem mark_out (w : Word) (s : Bank Reg) (z : s.reg .zero=0) (inside : s.reg (.ptr .candidate)<w.length) :
    (mark.run w s).out=s.out++pulseAt (events .top w) (remaining w (s.reg (.ptr .outer)+1))
      (s.reg (.ptr .candidate)) := by
  let c:=(classify .candidate signSlot).run w s
  have cz : c.reg .zero=0 := (class_zero ..).trans z
  obtain ⟨val_,out⟩:=classify_correct .candidate signSlot w s
  change (ifFlag .flag writeBoth skip |>.run w c).out=_
  rw [ifFlag_run _ _ _ _ _ cz,val_,pulse_iff _ _ _ inside]
  cases yes : signSlot (role w (s.reg (.ptr .candidate))) with
  | false => simp [keyAt,yes,c,skip,out]
  | true => simpa only [c,Bool.toNat_true,Nat.zero_lt_one,if_true,class_ptr,out,keyAt,yes,selected]
      using both_out w c cz

@[simp] theorem mark_ptr (p : Port) (ne : p≠.later) (w : Word) (s : Bank Reg) :
    (mark.run w s).reg (.ptr p)=s.reg (.ptr p) := by
  apply mark.keeps
  cases p <;> first | decide | contradiction

@[simp] theorem mark_zero (w : Word) (s : Bank Reg) : (mark.run w s).reg .zero=s.reg .zero :=
  mark.keeps w s _ (by decide)

private theorem mark_safe : Reg.ptr .candidate∉mark.changed := by decide

def rank := forInput (.ptr .candidate) mark mark_safe

theorem rank_out (w : Word) (b : Bank Reg) (z : b.reg .zero=0) (inside : b.reg (.ptr .outer)<w.length)
    (sgn : signSlot (role w (b.reg (.ptr .outer)))=true) :
    let keys:=((events .top w).filterMap Event.key).dedup
    (rank.run w b).out=b.out++List.replicate (keys.idxOf (remaining w (b.reg (.ptr .outer)+1))) true := by
  let v:=remaining w (b.reg (.ptr .outer)+1)
  let I (j : ℕ) (s : Bank Reg) := s.reg (.ptr .candidate)=j ∧ s.reg .zero=0 ∧
      s.reg (.ptr .outer)=b.reg (.ptr .outer) ∧ s.out=b.out++iterate j (pulseAt (events .top w) v)
  have all:=forInput_invariant _ mark mark_safe w b I (by simp [I,iterate,z]) (by
    intro j hj s curr
    obtain ⟨pos,zero,keep,out⟩:=curr
    have done_:=mark_out w s zero (by rwa [pos])
    simp only [I,updated_reg,updated_out,if_true,reduceCtorEq,if_false,mark_ptr .outer (by decide),mark_ptr .candidate (by decide),
      mark_zero,pos,zero,keep,done_,out,iterate_succ,v,List.append_assoc]
    simp)
  exact all.2.2.2.trans (congrArg (List.append b.out) (full_rank w _ inside sgn))

end PhysicalPnp.RingTapeSource.Machine
