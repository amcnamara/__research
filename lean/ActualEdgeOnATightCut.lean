/-! A tight cut carries an edge identity. Both sides may see parallel edges.
The incidence relation here keeps their original indices. -/

namespace ActualEdgeOnATightCut

variable {V E : Type} (inc : V → E → Prop) (side : V → Bool)

def Once (P : E → Prop) := ∃ e, P e ∧ ∀ f, P f → f = e

def Perfect (M : E → Prop) :=
  ∀ v, Once (fun e => inc v e ∧ M e)

def Touch (b : Bool) (e : E) := ∃ v, inc v e ∧ side v = b

def Cross (e : E) := Touch inc side true e ∧ Touch inc side false e

def Restrict (M : E → Prop) (b : Bool) (e : E) := M e ∧ Touch inc side b e

def Local (b : Bool) (i : E) (M : E → Prop) :=
  (∀ e, M e → Touch inc side b e) ∧
  (∀ v, side v = b → Once (fun e => inc v e ∧ M e)) ∧
  (∀ e, Cross inc side e → (M e ↔ e = i))

theorem project {M : E → Prop} (pm : Perfect inc M) (i : E)
    (one : ∀ e, Cross inc side e → (M e ↔ e = i)) (b : Bool) :
    Local inc side b i (Restrict inc side M b) := by
  refine ⟨fun _ h => h.2, ?_, ?_⟩
  · intro v hv
    obtain ⟨e, ⟨hi, he⟩, hu⟩ := pm v
    exact ⟨e, ⟨hi, he, v, hi, hv⟩, fun f hf => hu f ⟨hf.1, hf.2.1⟩⟩
  · intro e h
    have t : Touch inc side b e := by
      cases b
      · exact h.2
      · exact h.1
    exact ⟨fun he => (one e h).mp he.1, fun he => ⟨(one e h).mpr he, t⟩⟩

theorem paste {i : E} {L R : E → Prop}
    (left : Local inc side true i L) (right : Local inc side false i R) :
    Perfect inc (fun e => L e ∨ R e) := by
  intro v
  cases hv : side v with
  | false =>
    obtain ⟨e, ⟨hi, he⟩, hu⟩ := right.2.1 v hv
    refine ⟨e, ⟨hi, Or.inr he⟩, ?_⟩
    rintro f ⟨hf, hl | hr⟩
    · have c : Cross inc side f := ⟨left.1 f hl, v, hf, hv⟩
      exact hu f ⟨hf, (right.2.2 f c).mpr ((left.2.2 f c).mp hl)⟩
    · exact hu f ⟨hf, hr⟩
  | true =>
    obtain ⟨e, ⟨hi, he⟩, hu⟩ := left.2.1 v hv
    refine ⟨e, ⟨hi, Or.inl he⟩, ?_⟩
    rintro f ⟨hf, hl | hr⟩
    · exact hu f ⟨hf, hl⟩
    · have c : Cross inc side f := ⟨⟨v, hf, hv⟩, right.1 f hr⟩
      exact hu f ⟨hf, (left.2.2 f c).mpr ((right.2.2 f c).mp hr)⟩

#print axioms project
#print axioms paste
end ActualEdgeOnATightCut
