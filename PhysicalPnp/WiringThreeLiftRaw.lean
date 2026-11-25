import PhysicalPnp.WiringThreeLiftNine
import PhysicalPnp.WiringNinePhaseRaw

/-! A public row reader supplies the actual numerical clause addresses.
On the supported family, existence of a compatible low/high digit pair
over the three-element field is equivalent to original-word SAT. -/
namespace PhysicalPnp.WiringThreeLift.Nine

open SharingCircle (Site Order rot)
open WiringNinePhase (wires)

private theorem raw_feasible [Ring R] (w : Word) :
    (∃ (cs : List (List ℕ)) (x : ℕ→R), WiringNinePhase.Raw.readRows w=some cs ∧ Holds (ofPorts cs) x) ↔
    WiringNinePhase.Raw.Feasible R w := by
  simpa only [ports_iff] using WiringNinePhase.Raw.readRows_iff (R:=R) w

theorem raw_lift_iff (w : Word) :
    (∃ (cs : List (List ℕ)) (a t : ℕ→ZMod 3),WiringNinePhase.Raw.readRows w=some cs ∧
      Holds (ofPorts cs) a ∧ Holds (residual (ofPorts cs) a) t) ↔ WiringNinePhase.Raw.Feasible (ZMod 9) w := by
  rw [←raw_feasible]
  constructor
  · rintro ⟨cs,a,t,parsed,base,correct⟩
    exact ⟨cs,extension a t,parsed,(extension_iff _ a t base).mpr correct⟩
  · rintro ⟨cs,y,parsed,pass⟩
    obtain ⟨a,base,t,ok⟩:=(all_iff _).mp ⟨y,pass⟩
    exact ⟨cs,a,t,parsed,base,ok⟩

theorem raw_sat_iff (down : Order m) (mask : Fin m→Bool) (outside : ¬3∣m) (b : Bool)
    {name : Site (m*6) ↪ ℕ} {w : Word} (spells : WiringNinePhase.Raw.Spells (rot _) (wires down mask b) name w) :
    (∃ (cs : List (List ℕ)) (a t : ℕ→ZMod 3),WiringNinePhase.Raw.readRows w=some cs ∧
      Holds (ofPorts cs) a ∧ Holds (residual (ofPorts cs) a) t) ↔ HistoryCNF.BinarySAT w :=
  (raw_lift_iff w).trans (WiringNinePhase.Raw.nine_iff_sat down mask outside b spells)

theorem raw_obstruction (down : Order m) (mask : Fin m→Bool) (outside : ¬3∣m)
    {name : Site (m*6) ↪ ℕ} {w : Word} (spells : WiringNinePhase.Raw.Spells (rot _) (wires down mask false) name w) :
    ∃ cs, WiringNinePhase.Raw.readRows w=some cs ∧ (∃a : ℕ→ZMod 3,Holds (ofPorts cs) a) ∧
      ∀a : ℕ→ZMod 3,Holds (ofPorts cs) a → ¬∃t : ℕ→ZMod 3,Holds (residual (ofPorts cs) a) t := by
  letI : Fact (Nat.Prime 3):=⟨by decide⟩
  obtain ⟨cs,a,parsed,base⟩ := (raw_feasible w).mpr (WiringNinePhase.Raw.spelling_field (ZMod 3) down mask spells)
  refine ⟨cs,parsed,⟨a,base⟩,?_⟩
  rintro b lowOk ⟨t,hiOk⟩
  exact WiringNinePhase.Raw.spelling_no_nine down mask outside spells
    ((raw_lift_iff w).mp ⟨cs,b,t,parsed,lowOk,hiOk⟩)

/-- A singular one-row control. All three low digits solve the base system
of −3x=−3; only digit one lifts, with all three high digits available. -/
def sample : List (Row Unit) := [⟨[((),-3)],-3⟩]

theorem sample_base : ∀a : ZMod 3,Holds sample (fun _=>a) := by decide +kernel

theorem sample_correction : ∀a t : ZMod 3,Holds (residual sample (fun _=>a)) (fun _=>t) ↔ a=1 := by
  decide +kernel

end PhysicalPnp.WiringThreeLift.Nine
