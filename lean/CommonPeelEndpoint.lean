import Std

/- Effective domain and displacement types are arbitrary. Rows are Boolean
   functions on the original domain, before any coordinate change. -/
namespace CommonPeelEndpoint

variable {X V : Type} (shift : V → X → X)
abbrev Rows (X : Type) := (X → Bool) → Prop

def fixed (v : V) (f : X → Bool) : Prop := ∀ x, f (shift v x) = f x

/-- On a binary linear span this is a rank-one difference map.
The witness ensures the map has positive rank. -/
def line (S : Rows X) (v : V) : Prop :=
  (∃ f, S f ∧ ¬fixed shift v f) ∧
  ∀ f g, S f → S g → ¬fixed shift v f → ¬fixed shift v g →
    ∀ x, xor (f (shift v x)) (f x) = xor (g (shift v x)) (g x)

def terminal (S : Rows X) : Prop := ∀ v, ¬line shift S v

def included (U S : Rows X) : Prop := ∀ f, U f → S f

inductive path : Rows X → Rows X → Prop
  | stay (S) : path S S
  | move {S T} (v : V) (h : line shift S v)
      (tail : path (fun f => S f ∧ fixed shift v f) T) : path S T

theorem endpoint_subset {S T : Rows X} (p : path shift S T) : included T S := by
  induction p with
  | stay => exact fun _ h => h
  | move _ _ _ ih => exact fun f hf => (ih f hf).1

/-- Every terminal subcollection survives every legal deletion. -/
theorem largest {U S T : Rows X} (p : path shift S T)
    (stop : terminal shift U) (inside : included U S) : included U T := by
  induction p with
  | stay => exact inside
  | move v h _ ih =>
    apply ih
    intro f hf
    refine ⟨inside f hf, ?_⟩
    intro x
    by_cases e : f (shift v x) = f x
    · exact e
    have moved : ¬fixed shift v f := fun hi => e (hi x)
    exfalso
    apply stop v
    exact ⟨⟨f,hf,moved⟩,fun a b ha hb => h.2 a b (inside a ha) (inside b hb)⟩

theorem same_original_rows {S A B : Rows X}
    (p : path shift S A) (q : path shift S B)
    (ha : terminal shift A) (hb : terminal shift B) :
    ∀ f, A f ↔ B f := by
  intro f
  exact ⟨largest shift q ha (endpoint_subset shift p) f,
         largest shift p hb (endpoint_subset shift q) f⟩

#print axioms endpoint_subset
#print axioms largest
#print axioms same_original_rows
end CommonPeelEndpoint
