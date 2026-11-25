import PhysicalPnp.IncidenceBagColorSATMenuRaw
import PhysicalPnp.IncidenceBagColorNativeWitness
import PhysicalPnp.VerifierMaskHornRecoveryParityNative

/-! A five-state writer on the literal sign stream retains a unit's sign
for the following positive and negative occurrences. The native grammar
scanner copies its output onto the raw tape, clears the structural bits,
and returns the head to zero. The transition table is fixed for all files. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Native

open Std.Sat
open VerifierMaskHornRecovery
open VerifierMaskSlots (Phase)
open private phaseIds chars from PhysicalPnp.VerifierMaskHornRecoveryParityNative

inductive Stage
  | force
  | positive (value : Bool)
  | negative (value : Bool)
  deriving Fintype

def code : Mealy.Code Stage where
  first:=.force
  step
    | .force,b=>.positive b
    | .positive b,_=>.negative b
    | .negative _,_=>.force
  emit
    | .force,_=>true
    | .positive b,_=>b
    | .negative b,_=>!b

/-- A total function on original bit strings, including malformed inputs. -/
def mask := Mealy.output (SignStream.lift code)

private theorem trace (s : Bits k) (ids : List (Fin k)) :
    SignStream.Trace code .force (SignStream.truthTrace (groups ids s) s) .force := by
  induction ids with
  | nil=>exact .nil _
  | cons i ids ih=>
    have block : SignStream.Trace code .force (SignStream.truthTrace [unit i (s i),taut i] s) .force := by
      cases h:s i <;> simp [SignStream.truthTrace,unit,taut,h] <;>
        exact .cons rfl (.cons rfl (.cons rfl (.nil _)))
    exact block.append ih

theorem mask_eq (s : Bits k) : mask (file s)=VerifierMaskRigidity.fullMask (file s) (SignStream.onNat s) :=
  SignStream.full_output code (source s) s .force (trace s _)

private theorem model (s : Bits k) : ((source s).relabel Fin.val).eval (SignStream.onNat s)=true := by
  simpa [CNF.eval_relabel,Function.comp_def,SignStream.onNat] using (eval_iff s s).mpr rfl

theorem accepted (s : Bits k) : BinarySATVerifier.accepts (file s) (mask (file s))=true := by
  rw [mask_eq]
  exact VerifierMaskRigidity.fullMask_accepts _ _ (HistoryCNF.parse_serialize _) _ (model s)

theorem certifies (s : Bits k) : SAT.Native.Witness.Certifies (file s) (mask (file s)) :=
  (SAT.Native.Witness.accepts_iff ..).mp (accepted s)

/-- Reading the marked positive names recovers the forced signs on the
original numerical inputs, before packing or graph expansion. -/
theorem decoded (s : Bits k) (i : Fin k) :
    SAT.Native.Witness.valuation (file s) (mask (file s)) i.val=s i := by
  obtain ⟨F,parsed,good⟩:=SAT.Native.Witness.parses_model _ _ (accepted s)
  rw [file,HistoryCNF.parse_serialize] at parsed
  obtain rfl:=Option.some.inj parsed
  have eq:= (eval_iff s (SAT.Native.Witness.valuation (file s) (mask (file s)) ∘ Fin.val)).mp
    (by simpa only [CNF.eval_relabel] using good)
  exact congrFun eq i

private def stageIds : Stage ≃ Fin 5 where
  toFun | .force=>0 | .positive false=>1 | .positive true=>2 | .negative false=>3 | .negative true=>4
  invFun i:=match i.val with
    | 0=>.force | 1=>.positive false | 2=>.positive true | 3=>.negative false | _=>.negative true
  left_inv x:=by cases x with
    | force=>rfl
    | positive b | negative b=>cases b <;> rfl
  right_inv i:=by fin_cases i <;> rfl

private def controls : Mealy.Mode (Phase×Stage) ≃ Fin 32 :=
  let phase : Mealy.Mode (Phase×Stage) ≃ (Phase×Stage) ⊕ Bool :=
    ⟨fun | .boot=>.inr false | .read p=>.inl p | .home=>.inr true,
     fun | .inl p=>.read p | .inr false=>.boot | .inr true=>.home,
     fun p=>by cases p <;> rfl,fun p=>by rcases p with p|(_|_) <;> rfl⟩
  phase.trans ((((phaseIds.prodCongr stageIds).trans finProdFinEquiv).sumCongr finTwoEquiv.symm).trans finSumFinEquiv)

def machine := Mealy.machineWith (SignStream.lift code) controls chars
def display := Mealy.displayWith (SignStream.lift code) controls chars

theorem dimensions : machine.extraStates=32 ∧ machine.workSymbols=8 := ⟨rfl,rfl⟩

theorem fresh (x : Word) :
    let z:=machine.run (machine.initial x []) (2*x.length+3)
    z.control=.halt true ∧ MachineReduction.Fresh machine display (mask x) z :=
  Mealy.nativeWith (SignStream.lift code) controls chars x

theorem writes : MachineReduction.Writes mask :=
  ⟨machine,display,2*Polynomial.X+3,rfl,fun x=>⟨2*x.length+3,by simp,true,fresh x⟩⟩

theorem checked_inP : InP (fun x=>BinarySATVerifier.accepts x (mask x)) :=
  ProjectedWitnessInverse.check_written writes

theorem native_check (s : Bits k) :
    let x:=file s
    let w:=mask x
    let V:=BinarySATMembership.verifier
    (V.run (V.initial x w) (4*BinarySATVerifier.ticks x.length*(x.length+w.length+2))).control=.halt true :=
  (SAT.Native.Witness.native_check ..).mpr (certifies s)

end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Native
