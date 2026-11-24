import PhysicalPnp.ClauseSyndromeDeficient
import PhysicalPnp.ClauseSyndromeAvoid
import PhysicalPnp.ClauseSyndromeAxisSolver

/-! Count viable parity supports by excluding the deficient label components.
Once a support is found, a single matching decoder recovers all cell settings. -/
namespace PhysicalPnp.ClauseSyndrome.Deficient

open Independent (basis axisCells mix)

def explanations (cs : List (Cell r)) (t : Signal r) :=
  Avoid.count (basis cs) (forbidden cs) t

theorem explanations_eq (cs : List (Cell r)) (t : Signal r) :
    explanations cs t = Nat.card {u : Signal (basis cs).length //
      mix (basis cs) u=t ∧ Axis.Represents (axisCells cs) u} := by
  rw [explanations,Avoid.count_eq]
  apply congrArg Nat.card
  congr 1
  funext u
  exact propext (and_congr_right fun _=>(physically_assignable (axisCells cs) (Independent.aligned cs) u).symm)

def assemble (cs : List (Cell r)) (u : Signal (basis cs).length) := Axis.solve (axisCells cs) u

theorem assembled (cs : List (Cell r)) (t : Signal r) (u : Signal (basis cs).length) (ks : List Choice)
    (same : mix (basis cs) u=t) (set : assemble cs u=some ks) : reading cs ks=some t := by
  rw [←Independent.replay,Axis.sound _ _ _ set]
  exact congrArg some same

theorem assignable (cs : List (Cell r)) (u : Signal (basis cs).length) :
    (assemble cs u).isSome=true ↔ ∀b∈forbidden cs, ¬b⊆u :=
  (Axis.complete _ (Independent.aligned cs) _).trans
    ((Axis.matching_iff _ (Independent.aligned cs) _).trans (physically_assignable _ (Independent.aligned cs) _))

def solve (cs : List (Cell r)) (t : Signal r) :=
  (Avoid.solve (basis cs) (forbidden cs) t).bind (assemble cs)

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (ok : solve cs t=some ks) :
    reading cs ks=some t := by
  obtain ⟨u,h,set⟩ := Option.bind_eq_some_iff.mp ok
  exact assembled cs t u ks (Avoid.sound _ _ _ u h).1 set

theorem complete (cs : List (Cell r)) (t : Signal r) : (solve cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · intro found
    obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp found
    exact (reachable ..).mpr ⟨ks,sound cs t ks h⟩
  · intro hit
    have possible : ∃u, Avoid.Valid (basis cs) (forbidden cs) t u := (board cs t).mp hit
    obtain ⟨u,h⟩:=Option.isSome_iff_exists.mp ((Avoid.complete ..).mpr possible)
    have good:=Avoid.sound _ _ _ u h
    simpa [solve,h] using (assignable cs u).mpr good.2

end PhysicalPnp.ClauseSyndrome.Deficient
