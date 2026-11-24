import PhysicalPnp.VerifierMaskHornRecoveryParityFiber

/-! Executable numbering for the physical signed-chain mask writer. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.ParityChain
open VerifierMaskSlots (Phase)
open QuantumRawParity (Bits word)

private def phaseIds : Phase ≃ Fin 6 where
  toFun | .top=>0 | .clause=>1 | .sign=>2 | .tag=>3 | .digit=>4 | .stop=>5
  invFun i:=match i.val with
    | 0=>.top | 1=>.clause | 2=>.sign | 3=>.tag | 4=>.digit | _=>.stop
  left_inv p:=by cases p <;> rfl
  right_inv i:=by fin_cases i <;> rfl

private def stageIds : Stage ≃ Fin 13 where
  toFun
    | .first=>0 | .left false=>1 | .left true=>2 | .sign false=>3 | .sign true=>4
    | .second false false=>5 | .second false true=>6 | .second true false=>7 | .second true true=>8
    | .last false false=>9 | .last false true=>10 | .last true false=>11 | .last true true=>12
  invFun i:=match i.val with
    | 0=>.first | 1=>.left false | 2=>.left true | 3=>.sign false | 4=>.sign true
    | 5=>.second false false | 6=>.second false true | 7=>.second true false | 8=>.second true true
    | 9=>.last false false | 10=>.last false true | 11=>.last true false | _=>.last true true
  left_inv s:=by
    cases s with
    | first=>rfl
    | left p | sign p=>cases p <;> rfl
    | second p z | last p z=>cases p <;> cases z <;> rfl
  right_inv i:=by fin_cases i <;> rfl

private def controls : Mealy.Mode (Phase×Stage) ≃ Fin 80 :=
  let order : Mealy.Mode (Phase×Stage) ≃ (Phase×Stage) ⊕ Bool :=
    ⟨fun | .boot=>.inr false | .read q=>.inl q | .home=>.inr true,
     fun | .inl q=>.read q | .inr false=>.boot | .inr true=>.home,
     fun q=>by cases q <;> rfl, fun q=>by rcases q with q|(t|t) <;> rfl⟩
  order.trans ((((phaseIds.prodCongr stageIds).trans finProdFinEquiv).sumCongr finTwoEquiv.symm).trans finSumFinEquiv)

private def chars : (Bool×Mark) ≃ Fin 8 :=
  (finTwoEquiv.symm.prodCongr ConeLoader.markIndex).trans finProdFinEquiv

def machine := Mealy.machineWith (SignStream.lift code) controls chars
def display := Mealy.displayWith (SignStream.lift code) controls chars

theorem native (x : Word) :
    let z:=machine.run (machine.initial x []) (2*x.length+3)
    z.control=.halt true ∧ MachineReduction.Fresh machine display (proposal x) z :=
  Mealy.nativeWith (SignStream.lift code) controls chars x

theorem ports : machine.extraStates=80 ∧ machine.workSymbols=8 := ⟨rfl,rfl⟩

end PhysicalPnp.VerifierMaskHornRecovery.ParityChain
