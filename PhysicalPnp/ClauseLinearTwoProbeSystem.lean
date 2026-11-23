import PhysicalPnp.ClausePairProbe

/-! Two-site testing after fixing both signed input literals. The system
contains the two requested units and exactly the clauses of remaining length
at most two. The returned candidate is rechecked against the original file
when a genuine witness is requested. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict)
open GroundReadoutBinary (holds Clause clause)

def residual (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) : Formula n :=
  restrict (restrict F i a) j b

def system (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) : List (Clause n) :=
  ((j,b),(j,b))::ClausePairProbe.system (residual F i a j b) i a

def Feasible (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (x : Fin n→Bool) :=
  x i=a ∧ x j=b ∧ ∀r∈residual F i a j b,r.length≤2 → r.eval x=true

theorem system_iff (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (x : Fin n→Bool) :
    holds (system F i a j b) x ↔ Feasible F i a j b x := by
  have keep := ClausePairProbe.system_iff (residual F i a j b) i a x
  unfold holds at keep
  simp only [system,holds,List.forall_mem_cons,keep,ClausePairProbe.Feasible,Feasible]
  simp [clause,and_left_comm]

def candidate (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :=
  GroundReadoutBinarySolver.solve (system F i a j b)

def impossible (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :=
  (candidate F i a j b).isNone

theorem impossible_iff (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :
    impossible F i a j b=true ↔ ¬∃x,Feasible F i a j b x := by
  simp [impossible,candidate,Option.isNone_iff_eq_none,GroundReadoutBinarySolver.none_iff,system_iff]

theorem original_feasible (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (x : Fin n→Bool)
    (sat : F.eval x=true) (hi : x i=a) (hj : x j=b) : Feasible F i a j b x := by
  have h : (residual F i a j b).eval x=true := by
    rw [residual,ClausePairBlindRestriction.eval_restrict,←hj,Function.update_eq_self,
      ClausePairBlindRestriction.eval_restrict,←hi,Function.update_eq_self,sat]
  exact ⟨hi,hj,fun c hc _=>List.all_eq_true.mp h c hc⟩

theorem sound (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (bad : impossible F i a j b=true) :
    ¬∃x,F.eval x=true ∧ x i=a ∧ x j=b := by
  rintro ⟨x,sat,hi,hj⟩
  exact (impossible_iff ..).mp bad ⟨x,original_feasible F i a j b x sat hi hj⟩

def checked (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :=
  (candidate F i a j b).filter (fun v=>F.eval v.get)

theorem checked_sound (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (v : Vector Bool n)
    (h : checked F i a j b=some v) : F.eval v.get=true ∧ v.get i=a ∧ v.get j=b := by
  cases hit : candidate F i a j b with
  | none => simp [checked,hit] at h
  | some u =>
    have both : u=v ∧ F.eval v.get=true := by simpa [checked,hit] using h
    obtain ⟨rfl,yes⟩ := both
    have allowed := (system_iff ..).mp (GroundReadoutBinarySolver.sound _ u hit)
    exact ⟨yes,allowed.1,allowed.2.1⟩

end PhysicalPnp.ClauseLinearTwoProbe
