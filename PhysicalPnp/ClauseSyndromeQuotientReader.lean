import PhysicalPnp.ClauseSyndromeQuotientPrepare
import PhysicalPnp.ClauseSyndromeFiberReader
import PhysicalPnp.ClauseMatchedPairsSyndromeBackend

/-! Finish the irreducible residual by testing the empty syndrome when no
cells survive, or by the general complete label-fiber reader. All successful
settings are restored before the raw witness is checked. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient

def finish : List (Cell r)→Signal r→Option (List Choice)
  | [],t=>if t=∅ then some [] else none
  | c::cs,t=>Fiber.solve (c::cs) t

theorem finish_sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (yes : finish cs t=some ks) : reading cs ks=some t := by
  cases cs with
  | nil=>
    by_cases h : t=∅ <;> simp [finish,h] at yes
    simp [yes,h,reading]
  | cons c cs=>exact Fiber.sound _ _ _ yes

theorem finish_complete (cs : List (Cell r)) (t : Signal r) :
    (finish cs t).isSome=true ↔ t∈outputs cs := by
  cases cs with
  | nil=>by_cases h : t=∅ <;> simp [finish,h,outputs]
  | cons c cs=>exact Fiber.complete _ _

def solve (cs : List (Cell r)) (t : Signal r) := runWith finish cs t

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (yes : solve cs t=some ks) : reading cs ks=some t := run_sound finish finish_sound cs t ks yes

theorem complete (cs : List (Cell r)) (t : Signal r) : (solve cs t).isSome=true ↔ t∈outputs cs :=
  run_complete finish finish_sound finish_complete cs t

def backend : ClauseMatchedPairs.Syndrome.Backend where
  run gs t:=solve gs.flatten t
  sound gs t ks:=sound gs.flatten t ks
  complete gs t:=complete gs.flatten t

def readWith (planner : ClauseMatchedPairs.Syndrome.Planner) :=
  ClauseMatchedPairs.Syndrome.readUsing backend planner

def raw := readWith fun p=>ClauseMatchedPairs.Syndrome.defaultPlan p.formula

theorem raw_checked (w mask : Word) (yes : raw w=some mask) : BinarySATVerifier.accepts w mask=true :=
  ClauseMatchedPairs.Syndrome.using_checked backend _ w mask yes

theorem raw_complete (w : Word) : (raw w).isSome=true ↔ HistoryCNF.BinarySAT w :=
  ClauseMatchedPairs.Syndrome.using_complete backend _ w

end PhysicalPnp.ClauseSyndrome.Quotient
