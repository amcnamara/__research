import PhysicalPnp.IsingPinnedFeasibility
import PhysicalPnp.SerializedExtensionSearch

/-! Exact feasibility experiments on one fixed physical bond list recover a
directly checked word. The checker is also sound on arbitrary detector replies. -/

namespace PhysicalPnp.IsingWitnessSearch

open WordExtensionSearch
open VerifierExtensionPins (pins acceptsWord)

def ask (V : Machine) (x : Word) (w t : ℕ) (q : Query) : Bool :=
  IsingPinnedFeasibility.query (ParsimoniousCNF.verifierCNF V x w t)
    (pins (HistoryCNF.siteCount V) w (t+t+1) q)

theorem accurate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Accurate (acceptsWord V x t) w (ask V x w t) := by
  intro q legal
  exact (IsingPinnedFeasibility.query_iff _ _).trans
    (VerifierExtensionPins.models_iff_hit V x w t total q legal)

theorem longest (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Spec (acceptsWord V x t) w (seek (ask V x w t) w).result :=
  seek_correct w (accurate V x w t total)

theorem same_reply (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (q : Query) (legal : Valid w q) :
    ask V x w t q = HistoryCNF.binarySATLanguage (SerializedExtensionSearch.emit V x w t q) :=
  Bool.eq_iff_iff.mpr (((accurate V x w t total) q legal).trans
    ((SerializedExtensionSearch.accurate V x w t total) q legal).symm)

def check (V : Machine) (x : Word) (w t : ℕ) : Option Word → Option (Thermal.AcceptingCertificates V x w t)
  | none => none
  | some z =>
    if h : z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true then
      some ⟨Thermal.encodeWord z h.1, by simpa using h.2⟩
    else none

def recover (V : Machine) (x : Word) (w t : ℕ) (detector : Query → Bool) :=
  check V x w t (seek detector w).result

/-- Even a faulty sequence of replies cannot manufacture a passing word. -/
theorem checked (V : Machine) (x : Word) (w t : ℕ) (detector : Query → Bool)
    {c : Thermal.AcceptingCertificates V x w t} (found : recover V x w t detector = some c) :
    (seek detector w).result = some (Thermal.word c.val) ∧
      (Thermal.word c.val).length ≤ w ∧ (V.run (V.initial x (Thermal.word c.val)) t).control = .halt true := by
  refine ⟨?_,Thermal.word_bound _,c.property⟩
  unfold recover at found
  cases outcome : (seek detector w).result with
  | none => simp [outcome, check] at found
  | some z =>
    rw [outcome] at found
    by_cases h : z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true
    · simp only [check, dif_pos h, Option.some.injEq] at found
      subst c
      simp
    · simp [check,h] at found

theorem success (V : Machine) (x : Word) (w t : ℕ) (detector : Query → Bool)
    (correct : Accurate (acceptsWord V x t) w detector) :
    (recover V x w t detector).isSome = true ↔ Thermal.Accepts V x w t := by
  have outcome := seek_correct w correct
  unfold recover
  cases r : (seek detector w).result with
  | none =>
    rw [r] at outcome
    simp only [check, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨z,size,yes⟩
    exact outcome z size yes
  | some z =>
    rw [r] at outcome
    have valid : z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true := ⟨outcome.2.1,outcome.1⟩
    simp only [check, dif_pos valid, Option.isSome_some, true_iff]
    exact ⟨z,valid⟩

theorem physical_success (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (recover V x w t (ask V x w t)).isSome = true ↔ Thermal.Accepts V x w t :=
  success V x w t _ (accurate V x w t total)

end PhysicalPnp.IsingWitnessSearch
