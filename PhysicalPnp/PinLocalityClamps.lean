import PhysicalPnp.PinLocalitySparse
import PhysicalPnp.PinLocalityCNF

/-!
Compile every probe from the sparse fixed bank into at most one ordinary
coordinate-clamp experiment on the same physical device. Contradictions
have a known negative reply and require no experiment.
-/

namespace PhysicalPnp.PinLocalityClamps

open PinLocality (Clamp mask mem_mask)
open PinLocalitySparse (Pattern)
open LocalReferenceSpin (Formula)

def extend (prior : Option (Clamp d)) (i : Fin d) (b : Bool) : Option (Clamp d) := do
  let p ← prior
  match p i with
  | none => some (Function.update p i (some b))
  | some c => if c = b then some p else none

def compile : Pattern d → Option (Clamp d)
  | [] => some (fun _ => none)
  | (i,b)::ps => extend (compile ps) i b

def Allowed (p : Option (Clamp d)) (x : Transmission.Word d) := ∃ q, p = some q ∧ x ∈ mask q

private theorem free_pin (p : Clamp d) (i : Fin d) (b : Bool) (free : p i = none)
    (x : Transmission.Word d) : x ∈ mask (Function.update p i (some b)) ↔ x i = b ∧ x ∈ mask p := by
  simp only [mem_mask]
  constructor
  · intro fixed
    refine ⟨fixed i b (by simp),?_⟩
    intro j c hj
    by_cases eq : j = i
    · subst j
      simp [free] at hj
    · exact fixed j c (by simpa [Function.update_of_ne eq] using hj)
  · rintro ⟨bit,fixed⟩ j c hj
    by_cases eq : j = i
    · subst j
      have eqb : b = c := by simpa using hj
      exact bit.trans eqb
    · exact fixed j c (by simpa [Function.update_of_ne eq] using hj)

theorem extend_spec (prior : Option (Clamp d)) (i : Fin d) (b : Bool) (x : Transmission.Word d) :
    Allowed (extend prior i b) x ↔ x i = b ∧ Allowed prior x := by
  cases prior with
  | none => simp [extend,Allowed]
  | some p =>
    cases h : p i with
    | none => simp [extend,h,Allowed,free_pin p i b h]
    | some c =>
      by_cases eq : c = b
      · subst c
        simp [extend,h,Allowed]
        exact fun hx => (mem_mask p x).mp hx i b h
      · simp [extend,h,eq,Allowed]
        intro val hx
        exact eq (((mem_mask p x).mp hx i c h).symm.trans val)

theorem compile_spec (ps : Pattern d) (x : Transmission.Word d) :
    PinningOrder.accepts ps x = true ↔ Allowed (compile ps) x := by
  induction ps with
  | nil => simp [compile, Allowed, mem_mask, PinningOrder.accepts]
  | cons p ps ih =>
    obtain ⟨i,b⟩ := p
    simpa [compile,extend_spec,PinningOrder.accepts] using and_congr_right (fun _ : x i = b => ih)

def physical (F : Formula d) (ps : Pattern d) : Bool :=
  match compile ps with
  | none => false
  | some p => IsingPinnedFeasibility.query F p

theorem physical_reply (F : Formula d) : physical F = PinLocalitySparse.reply (PinLocalityCNF.models F) := by
  funext ps
  apply Bool.eq_iff_iff.mpr
  cases h : compile ps with
  | none =>
    simp [physical,h,PinLocalitySparse.reply,Finset.Nonempty,PinningOrder.select,compile_spec,Allowed]
  | some p =>
    simp only [physical,h, IsingPinnedFeasibility.query_iff,PinLocalitySparse.reply,
      decide_eq_true_eq,Finset.Nonempty,PinningOrder.select,Finset.mem_filter,
      compile_spec,Allowed,Option.some.injEq,exists_eq_left',PinLocalityCNF.models,
      Finset.mem_univ,true_and,mem_mask]
    constructor
    · rintro ⟨⟨x,model⟩,good⟩
      exact ⟨x,model,good⟩
    · rintro ⟨x,model,good⟩
      exact ⟨⟨x,model⟩,good⟩

/-- Every submitted query uses the original device's existing word ports.
The fixed list has `(2*d+1)^(t+1)` entries, including redundant probes. -/
theorem physical_recovery (F : Formula d) (few : (PinLocalityCNF.models F).card ≤ t+1) :
    PinLocalitySparse.recover d t (physical F) = PinLocalityCNF.models F ∧
    (PinLocalitySparse.bank d (t+1)).length = (2*d+1)^(t+1) := by
  rw [physical_reply]
  exact ⟨PinLocalitySparse.recovery _ few, PinLocalitySparse.bank_length _ _⟩

theorem physical_find_one (F : Formula d) (live : (PinLocalityCNF.models F).Nonempty)
    (few : (PinLocalityCNF.models F).card ≤ r) :
    ∃ x ∈ PinLocalityCNF.models F, PinLocalitySparse.first d r.log2 (physical F) = some x := by
  rw [physical_reply]
  exact PinLocalitySparse.find_one _ live few

end PhysicalPnp.PinLocalityClamps
