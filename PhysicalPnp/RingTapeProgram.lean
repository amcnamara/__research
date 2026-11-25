import PhysicalPnp.RingTapeBasic

/-! Iterate a finite cursor program once per original input bit. The loop
counter remains visible to the body, and all internal branches may depend
on the measured bits and on cursor comparisons. Nested input scans have a
polynomial clock on every word, including malformed encodings. -/
namespace PhysicalPnp.RingTape

open HistoryWriter.Stream
open private layout_delimiter from PhysicalPnp.UnaryClock
variable {R : Type} [DecidableEq R]

inductive Loop | init | test | advance deriving Fintype, DecidableEq

private def bodyLabel : Option Q→Option (Loop⊕Q)
  | none => some (.inl .advance)
  | some q => some (.inr q)

private def loopCode (r : R) (a : Program R) : Graph R (Loop⊕a.Label)
  | .inl .init => .point r (fun _ => .reset (some (.inl .test)))
  | .inl .test => .point r (fun v => .stay (if v.raw=.delimiter then none else bodyLabel a.entry))
  | .inl .advance => .point r (fun _ => .bump (some (.inl .test)))
  | .inr q => (a.code q).map bodyLabel

def passes (r : R) (f : Bank R→Bank R) : ℕ→Bank R→Bank R
  | 0,b => b
  | k+1,b =>
    let c := f b
    passes r f k (HistoryWriter.Stream.set c r (c.reg r+1))

theorem passes_keeps (r : R) (f : Bank R→Bank R) (i : R) (ne : i≠r)
    (keep : ∀b,(f b).reg i=b.reg i) (k : ℕ) (b : Bank R) :
    (passes r f k b).reg i=b.reg i := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [passes,ih,HistoryWriter.Stream.set,Function.update_of_ne ne,keep]

private theorem scan (r : R) (a : Program R) (safe : r∉a.changed) (w : Word)
    (k : ℕ) (b : Bank R) (end_ : b.reg r+k=w.length) :
    ∃t≤1+k*(a.clock.eval w.length+2),Path (loopCode r a) w (some (.inl .test)) b t none
      (passes r (a.run w) k b) := by
  have delimiter (s : Bank R) : (view w s r).raw=.delimiter ↔ s.reg r=w.length := by
    simpa only [view,Int.natCast_inj] using layout_delimiter w [] (s.reg r)
  induction k generalizing b with
  | zero =>
    have atEnd := (delimiter b).mpr (by omega)
    refine ⟨1,by simp,.step ?_⟩
    simp only [loopCode,next,atEnd,if_true,passes]
    exact .nil _ _
  | succ k ih =>
    have inside : (view w b r).raw≠.delimiter := fun h => by have e := (delimiter b).mp h;omega
    let c := a.run w b
    let d := HistoryWriter.Stream.set c r (c.reg r+1)
    have endD : d.reg r+k=w.length := by
      have keep := a.keeps w b r safe
      simp only [d,HistoryWriter.Stream.set,Function.update_self,c,keep]
      omega
    obtain ⟨u,hu,p⟩ := a.executes w b
    have lifted := p.rename (F:=loopCode r a) Sum.inr bodyLabel (fun _ => rfl) (fun _ => rfl)
    obtain ⟨v,hv,tail⟩ := ih d endD
    have bump : Path (loopCode r a) w (some (.inl .advance)) c (v+1) none
        (passes r (a.run w) k d) := .step tail
    have both := lifted.append bump
    refine ⟨(u+(v+1))+1,?_,.step ?_⟩
    · rw [Nat.succ_mul]
      omega
    · simpa only [loopCode,next,inside,if_false,passes] using both

def forInput (r : R) (a : Program R) (safe : r∉a.changed) : Program R where
  Label := Loop⊕a.Label
  finiteLabel := by letI := a.finiteLabel;infer_instance
  code := loopCode r a
  entry := some (.inl .init)
  run := fun w b => passes r (a.run w) w.length (HistoryWriter.Stream.set b r 0)
  clock := 2+Budget.input*(a.clock+2)
  changed := r::a.changed
  keeps := by
    intro w b i h
    simp only [List.mem_cons,not_or] at h
    rw [passes_keeps r (a.run w) i h.1 (fun s => a.keeps w s i h.2)]
    simp [HistoryWriter.Stream.set,Function.update_of_ne h.1]
  executes := by
    intro w b
    let s := HistoryWriter.Stream.set b r 0
    have endS : s.reg r+w.length=w.length := by simp [s,HistoryWriter.Stream.set]
    obtain ⟨u,hu,p⟩ := scan r a safe w w.length s endS
    exact ⟨u+1,by simp only [Budget.add_value,Budget.mul_value,Budget.numeral,Budget.eval];omega,.step p⟩

end PhysicalPnp.RingTape
