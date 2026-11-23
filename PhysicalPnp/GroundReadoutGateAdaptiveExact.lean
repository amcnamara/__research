import PhysicalPnp.GroundReadoutGateCorruption

/-! An adaptive tester may choose a different majority-closed joint readout on
each branch. Its only observation at that node is membership of the supplied
exposed row in that readout. -/

namespace PhysicalPnp.GroundReadoutGateAdaptiveExact

open GroundReadoutGateSoundLower (Row Closed Valid criticalWord critical_valid)
open GroundReadoutGateCorruption (fault fault_invalid)

/-- Both subtrees may depend on the full preceding transcript, and each node
can use its own apparatus and hidden spins. -/
inductive Tree (b : ℕ) where
  | leaf (output : Bool)
  | query (R : Row b → Prop) (closed : Closed R) (yes no : Tree b)

namespace Tree

noncomputable def answer (R : Row b → Prop) (x : Row b) : Bool := @decide (R x) (Classical.propDecidable _)

@[simp] theorem answer_true (R : Row b → Prop) (x : Row b) : answer R x=true ↔ R x := by
  classical simp [answer]

noncomputable def run : Tree b → Row b → Bool
  | .leaf v,_ => v
  | .query R _ yes no,x => if answer R x then yes.run x else no.run x

def depth : Tree b → ℕ
  | .leaf _ => 0
  | .query _ _ yes no => max yes.depth no.depth+1

noncomputable def transcript : Tree b → Row b → List Bool
  | .leaf _,_ => []
  | .query R _ yes no,x =>
    let bit := answer R x
    bit :: (if bit then yes.transcript x else no.transcript x)

theorem transcript_length (t : Tree b) (x : Row b) : (t.transcript x).length ≤ t.depth := by
  induction t with
  | leaf => rfl
  | query R _ y n ihy ihn =>
    cases h : answer R x <;> simp only [transcript,depth,h,List.length_cons,ite_true,ite_false,
      Bool.false_eq_true,not_false_eq_true] <;> omega

theorem run_eq_of_transcript_eq (t : Tree b) (x y : Row b) (same : t.transcript x=t.transcript y) :
    t.run x=t.run y := by
  induction t with
  | leaf => rfl
  | query R _ yes no iy ino =>
    cases hx : answer R x <;> cases hy : answer R y <;>
      simp [transcript,hx,hy] at same <;> simp [run,hx,hy] <;> first | exact iy same | exact ino same

end Tree

end PhysicalPnp.GroundReadoutGateAdaptiveExact
