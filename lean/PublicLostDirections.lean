import PublicMissingSyndrome

/-! Actual changed query on the preceding public chart. The spare program
bit is at index none. In the binary matrix the dummy row is some none and
the validity row is none. Row counts and printed wire names are external. -/

namespace PublicLostDirections

open PublicMissingSyndrome

variable {I J K : Type} {fill : Label (Option I) J K → Prop}

def extend (a : Program I) (b : Bool) : Program (Option I)
  | none => b
  | some i => a i

def ignoreBit (V : Test I J) : Test (Option I) J :=
  fun u => V (fun i => u (some i))

def slot (i : Option (Option I)) : Bool :=
  match i with
  | some none => true
  | _ => false

def position (w : Witness J) : Label (Option I) J K :=
  ⟨false, fun i j => slot i && tailBit w j, fun _ => false⟩

theorem nonzero (w : Witness J) : (position w : Label (Option I) J K) ≠ hole := by
  intro h
  exact Bool.noConfusion (congrArg (fun x => x.matrix (some none) none) h)

theorem independent {u v : Witness J}
    (h : (position u : Label (Option I) J K) = position v) : u = v := by
  funext j
  exact congrArg (fun x => x.matrix (some none) (some j)) h

variable (V : Test I J) (a : Program I) (extra : J → Prop)

/-- Old labels at program (a,0), with the original activation polarity. -/
def original (x : Word (Option I) J K fill) :=
  image (ignoreBit V) (extend a false) x

/-- Require the candidate flag. The retained first column selects the
other copy. Every entry not in the dummy row is kept zero. Optional
payload partners on the dummy row toggle their witness columns. -/
def passes (x : Word (Option I) J K fill) : Prop :=
  let y := original V a x
  payload x none = true ∧
    y.reserve = false ∧ (∀ k, y.pad k = false) ∧
    (∀ i, y.matrix i none = slot i) ∧
    (∀ i, slot i = false → ∀ j : J, y.matrix i (some j) = false) ∧
    (∀ j, extra j → (y.matrix (some none) (some j) ^^ payload x (some j)) = false)

/-- Check that regrouping the optional pair equation from the first
archive preserves its predicate, including the Boolean coercion. -/
theorem regroup (v w : Bool) :
    (v ^^ decide (w = false)) = true ↔ (v ^^ w) = false := by
  cases v <;> cases w <;> decide

theorem copied (w : Witness J) (ok : V a w = true) :
    original V a (.copy (fill := fill) (extend a true) w) = position w := by
  simp only [original,image,emit,position]
  congr 1
  funext i j
  have h : ignoreBit V (extend a true) w = true := ok
  cases i with
  | none => simp [slot,leftBit,h]
  | some i =>
    cases i <;> simp [slot,leftBit,extend]

theorem exact_word (x : Word (Option I) J K fill) :
    passes V a extra x ↔ ∃ w, x = .copy (extend a true) w ∧ V a w = true := by
  constructor
  · rintro ⟨flag, _, _, col, _, _⟩
    cases x with
    | ordinary => contradiction
    | spare => contradiction
    | copy u w =>
      have hu : u = extend a true := by
        funext i
        have h := col (some i)
        cases i <;> simpa [original,image,emit,leftBit,extend,tailBit,slot] using h
      subst u
      have h := col none
      refine ⟨w, rfl, ?_⟩
      simpa [original,image,emit,leftBit,tailBit,slot,ignoreBit,extend] using h
  · rintro ⟨w,rfl,ok⟩
    unfold passes
    rw [copied V a w ok]
    simp [position,payload,tailBit,slot]
    intro i hi j
    rw [hi]
    intro bad
    contradiction

theorem disjoint (x : Word (Option I) J K fill) (ok : passes V a extra x) :
    original V a x ≠ hole := by
  obtain ⟨w,rfl,h⟩ := (exact_word V a extra x).mp ok
  rw [copied V a w h]
  exact nonzero w

theorem same_signed_answer (j : J) (z b : Bool) :
    (∃ x : Word (Option I) J K fill, passes V a extra x ∧ (z ^^ tap j x) = b) ↔
    feasible (ignoreBit V) (extend a false) j fill hole z b := by
  rw [exact_missing]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨w,rfl,ok⟩ := (exact_word V a extra x).mp hx
    exact ⟨w,ok,h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨.copy (extend a true) w, (exact_word V a extra _).mpr ⟨w,rfl,hw⟩, h⟩

/-- In the hidden comparison, a singleton outside the set of addressed
tests reuses the empty transcript's reply. The opposite half must be hit. -/
theorem hidden_half {B : Type} (tails : Finset B) (addressed : Finset (Bool × B))
    (reply : Bool)
    (safe : ∀ b w, w ∈ tails → (b,w) ∉ addressed → b = reply) :
    tails.card ≤ addressed.card := by
  apply Finset.card_le_card_of_injOn (fun w => (!reply,w))
  · intro w hw
    by_contra absent
    have h := safe _ w hw absent
    cases reply <;> contradiction
  · intro u _ v _ e
    exact congrArg Prod.snd e

#print axioms regroup
#print axioms nonzero
#print axioms independent
#print axioms copied
#print axioms exact_word
#print axioms disjoint
#print axioms same_signed_answer
#print axioms hidden_half

end PublicLostDirections
