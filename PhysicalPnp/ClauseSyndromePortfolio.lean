import PhysicalPnp.ClauseSyndromeDeficientWork
import PhysicalPnp.ClauseSyndromeCutRaw
import PhysicalPnp.ClauseSyndromeFiberIndexed
import PhysicalPnp.ClauseSyndromeQuotientPrepare

/-! Pick a reader by the smallest of three observable exponents on a board.
Optional elimination of free cells precedes the portfolio and restores the
settings in the original order. -/
namespace PhysicalPnp.ClauseSyndrome.Portfolio

open Independent (basis)

inductive Method | frontier | fiber | components deriving DecidableEq, Repr

def choose (w d h : ℕ) : Method :=
  if w≤d ∧ w≤h then .frontier else if d≤h then .fiber else .components

def exponent : Method→ℕ→ℕ→ℕ→ℕ
  | .frontier,w,_,_=>w
  | .fiber,_,d,_=>d
  | .components,_,_,h=>h

theorem smallest (w d h : ℕ) : exponent (choose w d h) w d h=min w (min d h) := by
  by_cases a : w≤d ∧ w≤h
  · simp only [choose,if_pos a,exponent]; omega
  · by_cases b : d≤h <;> simp [choose,a,b,exponent] <;> omega

def method (cs : List (Cell r)) :=
  choose (Cut.width cs) (Fiber.excess (basis cs)) (Deficient.effective cs).length

def solve (cs : List (Cell r)) (t : Signal r) :=
  let bad:=Deficient.effective cs
  match choose (Cut.width cs) (Fiber.excess (basis cs)) bad.length with
  | .frontier=>(Cut.streamReport cs t).value
  | .fiber=>(Fiber.Indexed.measure cs t).value
  | .components=>(Deficient.measure cs bad t).value

private theorem run_eq (cs : List (Cell r)) (t : Signal r) : solve cs t=match method cs with
    | .frontier=>Cut.solve cs t | .fiber=>Fiber.solve cs t | .components=>Deficient.prunedSolve cs t := by
  unfold solve
  change (match method cs with | .frontier=>_ | .fiber=>_ | .components=>_)=_
  cases method cs <;> first | exact Cut.stream_value .. | exact Fiber.Indexed.value .. | exact Deficient.measure_value ..

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (ok : solve cs t=some ks) :
    reading cs ks=some t := by
  rw [run_eq] at ok
  cases branch : method cs <;> rw [branch] at ok
  · exact Cut.sound _ _ _ ok
  · exact Fiber.sound _ _ _ ok
  · exact Deficient.pruned_sound _ _ _ ok

theorem complete (cs : List (Cell r)) (t : Signal r) : (solve cs t).isSome=true ↔ t∈outputs cs := by
  rw [run_eq]
  cases method cs <;> first | exact Cut.complete .. | exact Fiber.complete .. | exact Deficient.pruned_complete ..

def reduced (cs : List (Cell r)) (t : Signal r) := Quotient.runWith solve cs t

theorem reduced_sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (ok : reduced cs t=some ks) :
    reading cs ks=some t := Quotient.run_sound solve sound _ _ _ ok

theorem reduced_complete (cs : List (Cell r)) (t : Signal r) : (reduced cs t).isSome=true ↔ t∈outputs cs :=
  Quotient.run_complete solve sound complete cs t

open ClauseMatchedPairs.Syndrome

def backend : Backend where
  run gs t:=reduced gs.flatten t
  sound gs t ks:=reduced_sound gs.flatten t ks
  complete gs t:=reduced_complete gs.flatten t

def raw := readUsing backend (fun p=>defaultPlan p.formula)

theorem checked (w mask : Word) (yes : raw w=some mask) : BinarySATVerifier.accepts w mask=true :=
  using_checked _ _ _ _ yes

theorem raw_complete (w : Word) : (raw w).isSome=true ↔ HistoryCNF.BinarySAT w := using_complete _ _ w

theorem native_iff : InP (fun w=>(raw w).isSome) ↔ PEqualsNP := by
  have agrees : (fun w=>(raw w).isSome)=HistoryCNF.binarySATLanguage :=
    funext fun w=>Bool.eq_iff_iff.mpr ((raw_complete w).trans (HistoryCNF.binarySATLanguage_correct w).symm)
  rw [agrees,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.ClauseSyndrome.Portfolio
