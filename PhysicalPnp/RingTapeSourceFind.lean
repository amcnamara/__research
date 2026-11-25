import PhysicalPnp.RingTapeSourceIndexed

/-! For a candidate sign, bounded scans detect all later occurrences of either the
candidate name or the outer literal name. The two accumulators are independent. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape BinarySATGrammar

def refPort : Bool→Port | true => .outer | false => .candidate
def acc : Bool→Reg | true => .found | false => .blocked

def ifFlag (r : Reg) (yes no : Program Reg) := branch .zero (fun v=>v.right (some r)) yes no

theorem ifFlag_run (r : Reg) (a b : Program Reg) (w : Word) (s : Bank Reg) (z : s.reg .zero=0) :
    (ifFlag r a b).run w s=if 0<s.reg r then a.run w s else b.run w s := by
  simp [ifFlag,branch,view,at_,z]

private theorem ref_ne (a : Bool) : refPort a≠.later := by cases a <;> decide
private theorem acc_ne (a : Bool) : acc (!a)≠acc a := by cases a <;> decide

@[simp] theorem remaining_clipped (w : Word) (i : ℕ) :
    remaining w (min i w.length+1)=remaining w (i+1) := by
  by_cases h:i≤w.length
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    simp [remaining,List.drop_eq_nil_of_le (by omega : w.length≤ i+1),
      List.drop_eq_nil_of_le (by omega : w.length≤w.length+1)]

@[simp] theorem equal_ptr (a b p : Port) (w : Word) (s : Bank Reg) :
    ((equalName a b).run w s).reg (.ptr p)=s.reg (.ptr p) :=
  (equalName a b).keeps w s _ (by decide +revert)

@[simp] theorem equal_acc (a b : Port) (c : Bool) (w : Word) (s : Bank Reg) :
    ((equalName a b).run w s).reg (acc c)=s.reg (acc c) :=
  (equalName a b).keeps w s _ (by cases c <;> decide +revert)

@[simp] theorem equal_zero (a b : Port) (w : Word) (s : Bank Reg) :
    ((equalName a b).run w s).reg .zero=s.reg .zero :=
  (equalName a b).keeps w s _ (by decide +revert)

@[simp] theorem class_ptr (a p : Port) (f : State→Bool) (w : Word) (s : Bank Reg) :
    ((classify a f).run w s).reg (.ptr p)=s.reg (.ptr p) := by simp [classify]

@[simp] theorem class_acc (a : Port) (c : Bool) (f : State→Bool) (w : Word) (s : Bank Reg) :
    ((classify a f).run w s).reg (acc c)=s.reg (acc c) := by cases c <;> simp [classify,acc]

@[simp] theorem class_zero (a : Port) (f : State→Bool) (w : Word) (s : Bank Reg) :
    ((classify a f).run w s).reg .zero=s.reg .zero := by simp [classify]

private def record (a : Bool) := seq (equalName .later (refPort a))
  (ifFlag .equal (put (acc a) true) skip)

private theorem record_value (a : Bool) (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) :
    let t:=(record a).run w s
    (0<t.reg (acc a) ↔ 0<s.reg (acc a) ∨ remaining w (s.reg (.ptr .later)+1)=
      remaining w (s.reg (.ptr (refPort a))+1)) ∧ t.out=s.out := by
  let u:=(equalName .later (refPort a)).run w s
  obtain ⟨eq,out⟩ := equalName_correct .later (refPort a) w s
  simp only [remaining_clipped] at eq
  have z : u.reg .zero=0 := (equal_zero ..).trans zero
  dsimp only [record,seq]
  rw [ifFlag_run _ _ _ _ _ z]
  by_cases same : 0<u.reg .equal
  · have nm:=eq.mp same
    rw [if_pos same]
    simp [u,nm,out]
  · have nm:=mt eq.mpr same
    rw [if_neg same]
    simp [u,nm,skip,out]

private def signVisit (a : Bool) := seq (classify .later signSlot) (ifFlag .flag (record a) skip)

private theorem sign_value (a : Bool) (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) :
    let t:=(signVisit a).run w s
    (0<t.reg (acc a) ↔ 0<s.reg (acc a) ∨ keyAt w (s.reg (.ptr .later))=
      some (remaining w (s.reg (.ptr (refPort a))+1))) ∧ t.out=s.out := by
  let u:=(classify .later signSlot).run w s
  have z : u.reg .zero=0 := (class_zero ..).trans zero
  obtain ⟨flagv,out⟩:=classify_correct .later signSlot w s
  dsimp only [signVisit,seq]
  rw [ifFlag_run _ _ _ _ _ z,flagv]
  cases h:signSlot (role w (s.reg (.ptr .later))) with
  | true => simpa only [u,h,Bool.toNat_true,Nat.zero_lt_succ,if_true,class_acc,class_ptr,keyAt,
      Option.some.injEq,out] using record_value a w u z
  | false => simp [u,h,skip,keyAt,out]

def visit (a : Bool) := branch (.ptr .candidate) (fun v=>v.right (some (.ptr .later))) (signVisit a) skip

theorem visit_value (a : Bool) (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) :
    let t:=(visit a).run w s
    (0<t.reg (acc a) ↔ 0<s.reg (acc a) ∨ s.reg (.ptr .candidate)<s.reg (.ptr .later) ∧
      keyAt w (s.reg (.ptr .later))=some (remaining w (s.reg (.ptr (refPort a))+1))) ∧
      t.out=s.out := by
  dsimp only [visit,branch,view,at_]
  by_cases more:s.reg (.ptr .candidate)<s.reg (.ptr .later)
  · simpa [more] using sign_value a w s zero
  · simp [more,skip]

@[simp] theorem visit_ptr (a : Bool) (p : Port) (w : Word) (s : Bank Reg) :
    ((visit a).run w s).reg (.ptr p)=s.reg (.ptr p) :=
  (visit a).keeps w s _ (by cases a <;> decide +revert)

@[simp] theorem visit_zero (a : Bool) (w : Word) (s : Bank Reg) :
    ((visit a).run w s).reg .zero=s.reg .zero :=
  (visit a).keeps w s _ (by cases a <;> decide)

private theorem visit_safe (a : Bool) : Reg.ptr .later∉(visit a).changed := by cases a <;> decide

def findLater (a : Bool) := seq (put (acc a) false) (forInput (.ptr .later) (visit a) (visit_safe a))

theorem findLater_correct (a : Bool) (w : Word) (b : Bank Reg) (z : b.reg .zero=0) :
    let t:=(findLater a).run w b
    (0<t.reg (acc a) ↔ Later w (remaining w (b.reg (.ptr (refPort a))+1)) (b.reg (.ptr .candidate)) w.length)
      ∧ t.out=b.out := by
  let I (j : ℕ) (s : Bank Reg) := s.reg (.ptr .later)=j ∧ s.reg .zero=0 ∧
    s.reg (.ptr (refPort a))=b.reg (.ptr (refPort a)) ∧ s.reg (.ptr .candidate)=b.reg (.ptr .candidate) ∧
    (0<s.reg (acc a) ↔ Later w (remaining w (b.reg (.ptr (refPort a))+1)) (b.reg (.ptr .candidate)) j) ∧
    s.out=b.out
  let init:=(put (acc a) false).run w b
  have start : I 0 (HistoryWriter.Stream.set init (.ptr .later) 0) := by
    cases a <;> simp [I,init,acc,refPort,z,Later]
  have all:=forInput_invariant _ (visit a) (visit_safe a) w init I start (by
    intro j hj s curr
    obtain ⟨pos,zero,keep,bound,seen,output⟩ := curr
    obtain ⟨found,out⟩:=visit_value a w s zero
    have stay : acc a≠Reg.ptr .later := by cases a <;> decide
    simp only [I,updated_reg,updated_out,if_true,reduceCtorEq,if_false,ref_ne,stay,visit_ptr,visit_zero,
      pos,zero,keep,bound,found,seen,later_succ,out,output]
    simp [ref_ne])
  exact ⟨all.2.2.2.2.1,all.2.2.2.2.2⟩

@[simp] theorem find_ptr (a : Bool) (p : Port) (ne : p≠.later) (w : Word) (s : Bank Reg) :
    ((findLater a).run w s).reg (.ptr p)=s.reg (.ptr p) := by
  apply (findLater a).keeps
  cases a <;> cases p <;> first | decide | contradiction

@[simp] theorem find_zero (a : Bool) (w : Word) (s : Bank Reg) :
    ((findLater a).run w s).reg .zero=s.reg .zero :=
  (findLater a).keeps w s _ (by cases a <;> decide)

@[simp] theorem find_other (a : Bool) (w : Word) (s : Bank Reg) :
    ((findLater a).run w s).reg (acc (!a))=s.reg (acc (!a)) :=
  (findLater a).keeps w s _ (by cases a <;> decide)

end PhysicalPnp.RingTapeSource.Machine
