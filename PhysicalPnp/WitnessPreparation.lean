import PhysicalPnp.WitnessPreparationCopy

/-! A polynomial native writer for any binary word function can prepare its
output as a private certificate while keeping the entire public word available. -/
namespace PhysicalPnp.WitnessPreparation

open ConeLoader MachineReduction
open private readSymbol from PhysicalPnp.ConeLoaderTable

theorem length_bound {f : Word → Word} (written : Writes f) :
    ∃p : Polynomial ℕ, ∀x : Word, (f x).length ≤ p.eval x.length := by
  obtain ⟨E,out,p,blank,run⟩ := written
  refine ⟨Polynomial.X+p,fun x=>?_⟩
  obtain ⟨t,bound,_,_,fresh⟩ := run x
  have len := output_length E out blank x _ t fresh
  simp only [Polynomial.eval_add,Polynomial.eval_X]
  omega

/-- The same compiler works for all writers, outputs and lengths, including
a writer returning a different-length candidate on an unreachable observation. -/
theorem prepares_of_writes {f : Word → Word} (written : Writes f) : HistoryBoundaryNative.Prepares f := by
  obtain ⟨E,out,p,blank,run⟩ := written
  let P := table E out
  let states := Fintype.equivFin (Mode E.extraStates)
  let alphabet := Fintype.equivFin (Cell E.workSymbols)
  let M := P.machine states alphabet
  let display : Symbol M.workSymbols → Mark := fun s => (readSymbol P alphabet s).visible
  let L := Polynomial.X+p
  let budget := 1+p+(L^2+2*(Polynomial.X+2)*L+2)
  refine ⟨M,display,budget,rfl,fun x=>?_⟩
  obtain ⟨t,bound,v,halt,fresh⟩ := run x
  let y := f x
  let work := (E.run (E.initial x []) t).tape
  obtain ⟨u,cheap,start⟩ := enter E out x y t v halt fresh
  let time := (1+u)+copyTime x.length 0 y.length
  have done_ : P.run (P.initial x) time = ⟨0,.inr true,mem work (layout x y) y.length⟩ := by
    rw [show time=(1+u)+copyTime x.length 0 y.length from rfl,Table.run_add,start]
    exact copy E out work x y fresh.2
  have view := P.view_run states alphabet (M.initial x []) time
  rw [P.view_initial,done_] at view
  refine ⟨time,?_,P.machine_halts states alphabet x time true (congrArg Frame.ctrl done_),
    (P.machine_pos states alphabet x time).trans (congrArg Frame.pos done_),?_⟩
  · have len := output_length E out blank x y t fresh
    have enough : y.length≤x.length+p.eval x.length := by omega
    simp only [time,copyTime,budget,L,Polynomial.eval_one,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_ofNat,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
    gcongr
    exact cheap.trans bound
  · funext j
    exact congrArg (fun c=>((Frame.tape c) j).visible) view

end PhysicalPnp.WitnessPreparation
