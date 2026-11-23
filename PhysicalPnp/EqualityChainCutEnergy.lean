import PhysicalPnp.IsingImprovement
import PhysicalPnp.SignedCutQuotientExamples

/-! Promote any proposed truth assignment into a simultaneous cut of the
published signed verifier. Its exact excess over standby counts false clauses.
The proposal need not be a model. -/

namespace PhysicalPnp.EqualityChainCut

open LocalReferenceSpin (Formula ClauseId Factor)
open PlanarVerifierReadout (rows columns problem spinIndex factorIndex)

def rowBits (F : Formula d) (on : Bool) (a : Fin d → Bool) (i : Fin (rows F)) :=
  LocalReferenceSpin.extend F on a ((spinIndex F).symm i)

def dataState (F : Formula d) (b : Bool) (a : Fin d → Bool) :=
  PlanarSpinGrid.extend (problem F) (rowBits F b a)

def gaugeState (F : Formula d) (b : Bool) (a : Fin d → Bool) :=
  IsingGaugeGrid.frame F false (dataState F b a)

def candidate (F : Formula d) (a : Fin d → Bool) :=
  SignedCut.flip (IsingImprovement.reference F) (IsingImprovement.pack F (gaugeState F true a))

def sourceCandidate (F : Formula d) (a : Fin d → Bool) :=
  SignedCut.flip (SignedCutQuotientExamples.standbySource F) (gaugeState F true a ∘ (IsingSelectorRecords.vertex F).symm)

theorem source_lift (F : Formula d) (a : Fin d → Bool) :
    IsingListPatch.lift (IsingTwoTrackVerifier.source F) (sourceCandidate F a) = candidate F a :=
  SignedCutQuotient.lift_flip ..

theorem inactive_state (F : Formula d) : (IsingImprovement.inactive F).val = gaugeState F false (fun _ => false) := rfl

theorem candidate_of_model (F : Formula d) (a : ParsimoniousCNF.Models F) :
    candidate F a.val = IsingImprovement.cutOfModel F a := rfl

def violations (F : Formula d) (a : Fin d → Bool) :=
  (F.filter (fun c => !c.eval a)).length

private def badFactor (F : Formula d) (a : Fin d → Bool) : Factor F → ℕ
  | .guard c => if F[c].eval a then 0 else 2
  | _ => 0

open private partialOr or_next factorEquiv from PhysicalPnp.LocalReferenceSpin
open private termEquiv from PhysicalPnp.PlanarSpinGrid

private theorem local_check (F : Formula d) (a : Fin d → Bool) (f : Factor F) :
    LocalReferenceSpin.check F (LocalReferenceSpin.extend F true a) f =
    match f with | .guard c => F[c].eval a | _ => true := by
  cases f with
  | switchBond i | lock i | seed c => rfl
  | wireBond i k => simp [LocalReferenceSpin.check,LocalReferenceSpin.extend,LocalReferenceSpin.wire]
  | gate o =>
    obtain ⟨c,k⟩ := o
    simp [LocalReferenceSpin.check,LocalReferenceSpin.extend,LocalReferenceSpin.acc,LocalReferenceSpin.socket,
      LocalReferenceSpin.wire,or_next]
  | guard c => simp [LocalReferenceSpin.check,LocalReferenceSpin.extend,LocalReferenceSpin.sw,
      LocalReferenceSpin.acc,partialOr,Std.Sat.CNF.Clause.eval]

private theorem gate_check (F : Formula d) (a : Fin d → Bool) (j : Fin (columns F)) :
    (IsingGrid.rule F (.gate j)).check (dataState F true a) =
    match (factorIndex F).symm j with | .guard c => F[c].eval a | _ => true := by
  rw [IsingGrid.rule_check]
  change (problem F).gate j (PlanarSpinGrid.values (problem F) (rowBits F true a) j)=_
  simpa only [PlanarVerifierReadout.gate_correct,rowBits,Equiv.symm_apply_apply] using local_check F a ((factorIndex F).symm j)

private theorem gate_excess (F : Formula d) (a : Fin d → Bool) (j : Fin (columns F)) :
    (IsingGrid.rule F (.gate j)).excess (dataState F true a) = badFactor F a ((factorIndex F).symm j) := by
  have chk := gate_check F a j
  have bound := IsingGates.excess_band (IsingGrid.rule F (.gate j)) (dataState F true a)
  cases f : (factorIndex F).symm j with
  | switchBond i | wireBond i k | lock i | seed c | gate o =>
    rw [f] at chk
    simp only [chk,if_true,Nat.mul_zero] at bound
    exact Nat.eq_zero_of_le_zero bound.2
  | guard c =>
    have impl {V : Type} (l r : IsingGates.Lit V) (s : V→Bool) : (IsingGates.Rule.implies l r).excess s =
        if (IsingGates.Rule.implies l r).check s then 0 else 2 := by
      cases e : l.eval s <;> cases g : r.eval s <;>
        simp [IsingGates.Rule.excess,IsingGates.Rule.check,IsingGates.allThree,e,g]
    rw [f] at chk
    simp only [IsingGrid.rule,f,IsingGrid.gateRule] at chk ⊢
    rw [impl,chk]
    rfl

private def penalty (F : Formula d) (a : Fin d → Bool) : IsingGrid.Term F → ℕ
  | .gate j => badFactor F a ((factorIndex F).symm j)
  | _ => 0

private theorem term_excess (F : Formula d) (a : Fin d→Bool) (t : IsingGrid.Term F) :
    (IsingGrid.rule F t).excess (dataState F true a) = penalty F a t := by
  have yes (h : PlanarSpinGrid.check (problem F) (dataState F true a) t=true) :
      (IsingGrid.rule F t).excess (dataState F true a)=0 := by
    have upper := (IsingGates.excess_band (IsingGrid.rule F t) (dataState F true a)).2
    rw [IsingGrid.rule_check,h] at upper
    simpa using upper
  cases t with
  | horizontal i j | vertical i j k => apply yes; simp [dataState,PlanarSpinGrid.check,PlanarSpinGrid.extend]
  | bind j k =>
    apply yes
    cases e : (problem F).port j k <;> simp [dataState,PlanarSpinGrid.check,PlanarSpinGrid.extend,PlanarSpinGrid.values,e]
  | gate j => exact gate_excess F a j

private theorem clause_sum (F : Formula d) (a : Fin d→Bool) :
    (∑ c : ClauseId F, if F[c].eval a then 0 else 2) = 2*violations F a := by
  have lists (G : Formula d) :
      (G.map (fun c => if c.eval a then 0 else 2)).sum = 2*(G.filter (fun c => !c.eval a)).length := by
    induction G with
    | nil => rfl
    | cons c cs ih => cases h : c.eval a <;> simp [h,ih,Nat.mul_add,Nat.add_comm]
  rw [← List.sum_ofFn]
  have eq := List.map_ofFn F.get (fun c : Std.Sat.CNF.Clause (Fin d) => if c.eval a then (0:ℕ) else 2)
  rw [List.ofFn_get] at eq
  exact (congrArg List.sum eq.symm).trans (lists F)

theorem data_energy (F : Formula d) (a : Fin d → Bool) :
    IsingGrid.energy F (dataState F true a)=IsingGrid.offset F+2*violations F a := by
  rw [IsingGrid.energy_split]
  simp_rw [term_excess]
  congr 1
  rw [← (termEquiv (rows F) (columns F)).symm.sum_comp (penalty F a)]
  simp only [Fintype.sum_sum_type,termEquiv,Equiv.coe_fn_symm_mk,penalty,Finset.sum_const_zero,zero_add]
  rw [(factorIndex F).symm.sum_comp (badFactor F a),← (factorEquiv F).symm.sum_comp (badFactor F a)]
  simpa [Fintype.sum_sum_type,factorEquiv,badFactor] using clause_sum F a

theorem logical_energy (F : Formula d) (a : Fin d → Bool) :
    IsingGaugeDecision.energy F (gaugeState F true a)=IsingGrid.offset F+2*violations F a := by
  have rd : IsingGaugeGrid.readAt F (IsingGaugeGrid.referenceSite F) (gaugeState F true a)=true := by
    change LocalReferenceSpin.extend F true a ((spinIndex F).symm ((spinIndex F) (LocalReferenceSpin.reference F)))=true
    rw [Equiv.symm_apply_apply]
    rfl
  rw [IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,rd,if_pos rfl,Nat.add_zero,
    IsingGaugeGrid.uniform_energy F _ (fun _ => rfl),gaugeState,IsingGaugeGrid.relative_frame,data_energy]

theorem candidate_weight (F : Formula d) (a : Fin d → Bool) :
    IsingImprovement.weight F (candidate F a) = 4*(violations F a:ℤ)-2 := by
  rw [IsingImprovement.weight_eq,candidate,SignedCut.flip_between,IsingImprovement.pack_energy,
    logical_energy,IsingImprovement.reference_energy,IsingTwoTrackVerifier.floor]
  omega

theorem source_weight (F : Formula d) (a : Fin d → Bool) :
    SignedCutQuotient.sourceWeight (IsingTwoTrackVerifier.source F) (SignedCutQuotientExamples.standbySource F)
      (sourceCandidate F a) = 2*(violations F a:ℤ)-1 := by
  have q := SignedCutQuotientExamples.standby_lift F (sourceCandidate F a)
  rw [source_lift,candidate_weight] at q
  omega

end PhysicalPnp.EqualityChainCut
