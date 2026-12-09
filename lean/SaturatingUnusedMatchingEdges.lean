import Std

namespace SaturatingUnusedMatchingEdges

variable {Edge Word : Type}

def Fits (uses : Word → Edge → Prop) (word : Word) (graph : Edge → Prop) : Prop :=
  ∀ e, uses word e → graph e

def Eligible (uses : Word → Edge → Prop) (host : Edge → Prop) (e : Edge) : Prop :=
  ∃ word, Fits uses word host ∧ uses word e

def Saturated (uses : Word → Edge → Prop) (host raw : Edge → Prop) (e : Edge) : Prop :=
  host e ∧ (Eligible uses host e → raw e)

theorem contains_raw {uses : Word → Edge → Prop} {host raw : Edge → Prop}
    (inside : ∀ e, raw e → host e) {e : Edge} (present : raw e) :
    Saturated uses host raw e :=
  ⟨inside e present, fun _ => present⟩

theorem same_words {uses : Word → Edge → Prop} {host raw : Edge → Prop}
    (inside : ∀ e, raw e → host e) (word : Word) :
    Fits uses word (Saturated uses host raw) ↔ Fits uses word raw := by
  constructor
  · intro allowed
    have in_host : Fits uses word host := fun e used => (allowed e used).1
    intro e used
    exact (allowed e used).2 ⟨word, in_host, used⟩
  · intro allowed e used
    exact contains_raw inside (allowed e used)

theorem original_rectangle {uses : Word → Edge → Prop} {host raw rectangle : Edge → Prop}
    (inside : ∀ e, raw e → host e)
    (safe : ∀ e, rectangle e → ¬ Saturated uses host raw e) :
    ∀ e, rectangle e → ¬ raw e :=
  fun e chosen present => safe e chosen (contains_raw inside present)

#print axioms same_words
#print axioms original_rectangle

end SaturatingUnusedMatchingEdges
