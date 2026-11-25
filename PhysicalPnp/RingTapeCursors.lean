import PhysicalPnp.RingTapeProgram

/-! Native cursor copying and an induction rule for input scans. The copy
clips at the source word's delimiter, so its polynomial clock also holds
on arbitrary starting banks. -/
namespace PhysicalPnp.RingTape
open HistoryWriter.Stream
open private layout_delimiter from PhysicalPnp.UnaryClock

variable {R : Type} [DecidableEq R]

theorem scan_induction (r : R) (f : Bank R→Bank R) (I : ℕ→Bank R→Prop)
    (stop : ℕ) (step : ∀j<stop,∀b,I j b→I (j+1)
      (HistoryWriter.Stream.set (f b) r ((f b).reg r+1))) (j k : ℕ) (b : Bank R)
    (remaining : j+k=stop) (start : I j b) : I stop (passes r f k b) := by
  induction k generalizing j b with
  | zero => simpa only [Nat.add_zero,passes] using (remaining ▸ start)
  | succ k ih => exact ih (j+1) _ (by omega) (step j (by omega) b start)

theorem forInput_invariant (r : R) (a : Program R) (safe : r∉a.changed) (w : Word) (b : Bank R)
    (I : ℕ→Bank R→Prop) (start : I 0 (HistoryWriter.Stream.set b r 0))
    (step : ∀j<w.length,∀s,I j s→I (j+1)
      (HistoryWriter.Stream.set (a.run w s) r ((a.run w s).reg r+1))) :
    I w.length ((forInput r a safe).run w b) :=
  scan_induction r (a.run w) I w.length step 0 w.length _ (Nat.zero_add _) start

omit [DecidableEq R] in
theorem bank_eq {a b : Bank R} (regs : ∀i,a.reg i=b.reg i) (out : a.out=b.out) : a=b := by
  cases a;cases b;congr;exact funext regs

private def copyCode (src dst : R) : Graph R Bool
  | false => .point dst (fun _ => .reset (some true))
  | true => .point dst (fun v => if v.right (some src) && v.raw != .delimiter then .bump (some true)
                                 else .stay none)

private theorem copying (src dst : R) (w : Word) (b : Bank R) (v : ℕ) (separate : dst≠src)
    (goal : ℕ) (size : goal=min (b.reg src) w.length) (ahead : v≤goal) :
    Path (copyCode src dst) w (some true) (HistoryWriter.Stream.set b dst v) (goal-v+1) none
      (HistoryWriter.Stream.set b dst goal) := by
  let atV (a : ℕ) := HistoryWriter.Stream.set b dst a
  have ptr (a : ℕ) : (atV a).reg dst=a := by simp [atV,HistoryWriter.Stream.set]
  have other (a : ℕ) : (atV a).reg src=b.reg src := by
    simp [atV,HistoryWriter.Stream.set,Function.update_of_ne separate.symm]
  have stop (a : ℕ) : (view w (atV a) dst).raw=.delimiter ↔ a=w.length := by
    simpa only [view,ptr,Int.natCast_inj] using layout_delimiter w [] (a:ℤ)
  have more (a : ℕ) : (view w (atV a) dst).right (some src)=decide (a<b.reg src) := by
    simp only [view,at_,ptr,other]
  generalize distance : goal-v=k
  induction k generalizing v with
  | zero =>
    have eq : v=goal := by omega
    subst v
    have done_ : ((view w (atV goal) dst).right (some src) && (view w (atV goal) dst).raw != .delimiter)=false := by
      by_cases h : goal<b.reg src
      · have end_ : goal=w.length := by omega
        simp [(stop _).mpr end_]
      · simp [more,h]
    have endStep : next w (atV goal) (copyCode src dst true)=(none,atV goal) := by
      simp only [copyCode,next,done_,Bool.false_eq_true,if_false]
    apply Path.step
    change Path (copyCode src dst) w (next w (atV goal) (copyCode src dst true)).1
      (next w (atV goal) (copyCode src dst true)).2 0 none (atV goal)
    rw [endStep]
    exact .nil _ _
  | succ k ih =>
    have advance : v<goal := by omega
    have go : ((view w (atV v) dst).right (some src) && (view w (atV v) dst).raw != .delimiter)=true := by
      have read : (view w (atV v) dst).raw≠.delimiter := fun h => by have eq := (stop _).mp h;omega
      simp [more,show v<b.reg src by omega,read]
    have moved : HistoryWriter.Stream.set (atV v) dst ((atV v).reg dst+1)=atV (v+1) := by
      simp [atV,HistoryWriter.Stream.set,Function.update_idem]
    have nextStep : next w (atV v) (copyCode src dst true)=(some true,atV (v+1)) := by
      simp only [copyCode,next,go,if_true,moved]
    apply Path.step
    change Path (copyCode src dst) w (next w (atV v) (copyCode src dst true)).1
      (next w (atV v) (copyCode src dst true)).2 (k+1) none (atV goal)
    rw [nextStep]
    exact ih (v+1) (by omega) (by omega)

/-- Transfer a bounded cursor value without changing the source or output. -/
def clone (src dst : R) (separate : dst≠src) : Program R where
  Label := Bool
  code := copyCode src dst
  entry := some false
  run := fun w b => HistoryWriter.Stream.set b dst (min (b.reg src) w.length)
  clock := Budget.input+2
  changed := [dst]
  keeps := by
    intro w b i h
    simp [HistoryWriter.Stream.set,Function.update_of_ne (by simpa using h : i≠dst)]
  executes := by
    intro w b
    let goal := min (b.reg src) w.length
    have copy := copying src dst w b 0 separate goal rfl (Nat.zero_le _)
    refine ⟨(goal-0+1)+1,?_,.step copy⟩
    change goal-0+1+1≤w.length+2
    have bound : goal≤w.length := min_le_right _ _
    omega

end PhysicalPnp.RingTape
