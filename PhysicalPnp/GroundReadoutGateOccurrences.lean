import PhysicalPnp.GroundReadoutGate
import PhysicalPnp.GroundReadoutTernary

/-! Literal gates in the actual verifier are ternary disjunction updates.
The ordered addresses are the incoming clause accumulator, variable socket,
and outgoing accumulator. -/

namespace PhysicalPnp.GroundReadoutGate

open LocalReferenceSpin (Formula Spin Occ literal acc socket)
open GroundReadoutTernary (program)
open SignedGroundMedian (combine middle)

def gate (sign : Bool) : Predicate := fun x => x 2 == (x 0 || (x 1 == sign))

/-- The three accepted rows have an inadmissible componentwise majority. -/
theorem not_closed_gate (sign : Bool) : ¬ Closed (gate sign) := by
  let a : Triple := ![false,!sign,false]
  let b : Triple := ![false,sign,true]
  let c : Triple := ![true,!sign,true]
  have rows : gate sign a=true ∧ gate sign b=true ∧ gate sign c=true ∧
      gate sign (combine middle a b c)=false := by
    cases sign <;> decide
  intro h
  have bad := h a b c rows.1 rows.2.1 rows.2.2.1
  exact Bool.noConfusion (bad.symm.trans rows.2.2.2)

def ports (F : Formula n) (o : Occ F) : Fin 3 → Spin F :=
  ![acc F o.1 o.2.castSucc,socket F o,acc F o.1 o.2.succ]

theorem occurrence_addresses (F : Formula n) (o : Occ F) :
    (program F (some (.gate o))).address=List.ofFn (ports F o) := by
  rcases o with ⟨c,k⟩
  rfl

theorem occurrence_read (F : Formula n) (o : Occ F) (s : Spin F → Bool) :
    (program F (some (.gate o))).read s = gate (literal F o).2 (s ∘ ports F o) := by
  rw [GroundReadoutTernary.factor]
  rcases o with ⟨c,k⟩
  rfl

theorem ports_injective (F : Formula n) (o : Occ F) : Function.Injective (ports F o) := by
  have h := LocalReferenceSpin.sites_nodup F (.gate o)
  change (program F (some (.gate o))).address.Nodup at h
  rw [occurrence_addresses,List.nodup_ofFn] at h
  exact h

/-- A local bit assignment can be written at all three public addresses. -/
def install (F : Formula n) (o : Occ F) (x : Triple) (s : Spin F) :=
  if s=ports F o 0 then x 0 else if s=ports F o 1 then x 1 else x 2

theorem install_ports (F : Formula n) (o : Occ F) (x : Triple) :
    install F o x ∘ ports F o=x := by
  have inj := ports_injective F o
  funext j
  fin_cases j <;> simp [install,inj.eq_iff]

/-- The truth table stored in the original program, inspected before any
assignment of the other spins. Every occurrence has exactly three slots. -/
def ordered (F : Formula n) : Occ F → Predicate
  | ⟨c,k⟩ => fun x => (program F (some (.gate ⟨c,k⟩))).table.get x

theorem ordered_gate (F : Formula n) (o : Occ F) : ordered F o=gate (literal F o).2 := by
  rcases o with ⟨c,k⟩
  funext x
  have p := install_ports F ⟨c,k⟩ x
  have read := occurrence_read F ⟨c,k⟩ (install F ⟨c,k⟩ x)
  rw [p] at read
  change (program F (some (.gate ⟨c,k⟩))).table.get _ = _ at read
  have inputs : (fun i => install F ⟨c,k⟩ x ((program F (some (.gate ⟨c,k⟩))).address.get i)) = x := by
    funext i
    fin_cases i
    · exact congrFun p (0 : Fin 3)
    · exact congrFun p (1 : Fin 3)
    · exact congrFun p (2 : Fin 3)
  rw [inputs] at read
  exact read

theorem occurrence_not_closed (F : Formula n) (o : Occ F) : ¬ Closed (ordered F o) :=
  ordered_gate F o ▸ not_closed_gate _

end PhysicalPnp.GroundReadoutGate
