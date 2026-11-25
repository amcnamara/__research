import PhysicalPnp.WiringCurveContraction

/-! Matched controls whose individual block transfers all permit a
phase. Opposed transpositions eliminate the common phase. Every Boolean
string independently chooses the remaining identity or swap blocks. -/
namespace PhysicalPnp.WiringCurve.Blocks

open SharingCircle

private abbrev first := Equiv.swap (0:Fin 3) 1
private abbrev other := Equiv.swap (1:Fin 3) 2
private theorem other_phases : allowed other={2} := by decide +kernel

def matched (s : Fin r→Bool) (yes : Bool) : Program (r+1) :=
  Fin.cases first (Fin.cases (if yes then first else other) (fun i=>if s i then first else 1))

private theorem bits (s : Fin r→Bool) (yes : Bool) (p : Fin 3) : p∈live (matched s yes) ↔
    p∈allowed first ∧ p∈allowed (if yes then first else other) ∧ ∀i,p∈allowed (if s i then first else 1) := by
  simp [live,matched,Fin.forall_fin_succ]

theorem matched_live (s : Fin r→Bool) (yes : Bool) : live (matched s yes)=if yes then {1} else ∅ := by
  ext p; rw [bits];cases yes with
  | false=>
    simp only [Bool.false_eq_true,if_false,swap_phases,other_phases,Finset.mem_singleton]
    constructor
    · rintro ⟨h,k,_⟩;exact False.elim ((by decide : (1:Fin 3)≠2) (h.symm.trans k))
    · intro h;simp at h
  | true=>
    simp only [if_true,swap_phases,Finset.mem_singleton]
    constructor
    · exact fun h=>h.1
    · rintro rfl;refine ⟨rfl,rfl,fun i=>?_⟩
      cases s i <;> simp [swap_phases,identity_phases]

theorem local_possible (s : Fin r→Bool) (yes : Bool) (j : Fin (r+2)) : (allowed (matched s yes j)).Nonempty := by
  refine Fin.cases ?_ (fun t=>Fin.cases ?_ (fun i=>?_) t) j
  · simp [matched,swap_phases]
  · change (allowed (if yes then first else other)).Nonempty
    cases yes <;> simp [swap_phases,other_phases]
  · cases h:s i <;> simp [matched,h,swap_phases,identity_phases]

theorem matched_count (s : Fin r→Bool) (yes : Bool) :
    Fintype.card {x : Fin ((3*(r+1)+3)*4)→Bool // (coded (rot _) (wires (matched s yes))).eval x=true}=
      if yes then 4^(r+2) else 0 := by rw [models,matched_live];cases yes <;> simp

theorem matched_outcome (s : Fin r→Bool) (yes : Bool) : HistoryCNF.BinarySAT (file (matched s yes)) ↔ yes=true := by
  rw [sat_iff,matched_live];cases yes <;> simp

theorem matched_length (s t : Fin r→Bool) (a b : Bool) : (file (matched s a)).length=(file (matched t b)).length :=
  same_length ..

theorem matched_injective (yes : Bool) : Function.Injective (fun s : Fin r→Bool=>file (matched s yes)) := by
  intro s t eq;have same:=file_injective _ eq;funext i
  have picked:=congrFun same i.succ.succ
  change (if s i then first else 1)=(if t i then first else 1) at picked
  cases hs:s i <;> cases ht:t i <;> simp_all
  all_goals exact absurd (congrArg (fun π : Order 3=>π 0) picked) (by decide)

theorem file_count (r : ℕ) : (Finset.univ.image (@file r)).card=6^(r+1) := by
  rw [Finset.card_image_of_injective _ (file_injective r),Finset.card_univ,program_count]

theorem matched_population (r : ℕ) (yes : Bool) :
    (Finset.univ.image (fun s : Fin r→Bool=>file (matched s yes))).card=2^r := by
  rw [Finset.card_image_of_injective _ (matched_injective yes)];simp [Fintype.card_fun]

/-- The written word specifies the coefficient of x. The constant
coefficient 1 and the ground field with five elements are fixed. -/
def CurveWord (w : Word) : Prop := ∃c : Five.Scalar,w=Writer.spell (c^2) ∧ Nat.card (Five.curve c).toProjective.Point≠6

def output (w : Word) := Writer.spell (Scan.coefficient w ^ 2)

theorem output_correct (ps : Program r) : CurveWord (output (file ps)) ↔ HistoryCNF.BinarySAT (file ps) := by
  rw [←projective_iff]
  constructor
  · rintro ⟨c,word_,count⟩;have same:=Writer.spell_injective word_
    have curves : Five.curve (Scan.coefficient (file ps))=Five.curve c:=by simp [Five.curve,same]
    rwa [curves]
  · exact fun ok=>⟨_,rfl,ok⟩

theorem output_writes : MachineReduction.Writes output := writes_curve

end PhysicalPnp.WiringCurve.Blocks
