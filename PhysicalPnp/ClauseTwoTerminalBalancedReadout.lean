import PhysicalPnp.ClauseTwoTerminalBalancedCount
import PhysicalPnp.ClauseTwoTerminalMultiplicityRoots

/-! Reading the original variable pins on a balanced physical panel gives
equal-size fibers for all satisfying assignments. Division by the common
fiber size also recovers the original number of models. -/
namespace PhysicalPnp.ClauseTwoTerminal.Balance

open LocalReferenceSpin (Formula)
open ClauseSpectralCompleteness (modelCount)

theorem uniform_roots (F : Formula n) (a : Fin n→Bool) :
    Nat.card (Multiplicity.RootFiber (pad F) a)=if F.eval a then scale F else 0 := by
  rw [Multiplicity.root_count,true_count,clause_count,eval]
  have e : 2*F.flatten.length-(F.length+F.flatten.length)=F.flatten.length-F.length := by omega
  rw [e]
  cases F.eval a <;> simp [scale]

theorem divide_count (F : Formula n) :
    Nat.card {zs : List Pins.Row // Pins.Common (publish (pad F)) zs}/scale F=modelCount F := by
  rw [uniform,Nat.mul_comm,Nat.mul_div_cancel _ (show 0<scale F by unfold scale; positivity)]

end PhysicalPnp.ClauseTwoTerminal.Balance
