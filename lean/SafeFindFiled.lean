import SafeFindReturn

namespace SafeFind.Raw
open Strip Print Trace

theorem guarantee_iff (S D : Schedule) (c : Machine.Table) (clock : Bound) :
    Guarantee S D c clock ↔ OnSquares S D transmit c clock := by
  rw [← service_iff]
  constructor
  · intro good p shape _ _ h r g ready _ live
    obtain ⟨t,b,lt,halt,read,elig,ok⟩ := good p shape h r g (certified shape ready)
      ((has_iff shape ready.legal.1).mpr live)
    exact ⟨_,_,lt,halt,read,elig,
      (has_iff shape (next_range (p:=p) ready.legal.1 (ready.full elig).1)).mp ok⟩
  · intro good p shape h r g step live
    have ready := step.1
    obtain ⟨t,b,lt,halt,read,elig,ok⟩ := good p shape h r g ready
      (valid_book shape (square_layout shape) ready) ((has_iff shape ready.legal.1).mp live)
    exact ⟨_,_,lt,halt,read,elig,
      (has_iff shape (next_range (p:=p) ready.legal.1 (ready.full elig).1)).mpr ok⟩

/-- The signed receipt can be requested on the original square layout.
Its target satisfies the unmodified input and its whole final history. -/
theorem filed (s d : Timer) (k : Bound) (c : Machine.Table) (clock : Bound) :
    let S := supply s
    let D := degree d k
    let rule := reader transmit c clock
    ∃ program : Stacks.Cmd, ∃ bound : Bound,
      ∀ p, Stacks.machine program bound (serialize p)=
        ([],serialize (publish S D rule p),[],[]) ∧
      (Padding.Shape p →
        let h := (ended S D rule p).2.1
        let w := (publish S D rule p).2.2
        (w≠[] ↔ (∃ x, Good p x) ∧ Calls S D c clock p) ∧
        (∀ y∈w, Good (lastFile p h) y ∧
          inspectTarget (grid p.1) (releases p.1) p y ∈ solve S D rule p ∧
          Target p h (inspectTarget (grid p.1) (releases p.1) p y))) := by
  intro S D rule
  have pos : ∀ n, 0<S n := fun _ => Nat.succ_pos _
  obtain ⟨program,bound,exactOut⟩ := Stacks.compile (publish_code
    (reader_code transmit_code c clock) (supply_code s) (degree_code d k) (degree_bound d k) pos)
  refine ⟨_,_,fun p => ⟨exactOut p,?_⟩⟩
  intro shape h w
  have same := receipt_exact (p:=p) shape (pos p.1) D rule
  have map : w = (solve S D rule p).map (liftLast p h) := same.1
  constructor
  · rw [map,ne_eq,List.map_eq_nil_iff,← ne_eq,exact_path (pos p.1),live_start,calls_iff shape,
      required_iff shape (pos p.1)]
  intro y hy
  rw [map] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨live,valid,label⟩ := same.2 x hx
  exact ⟨valid,by rw [label]; exact hx,by rw [label]; exact live⟩

#print axioms guarantee_iff
#print axioms filed
end SafeFind.Raw
