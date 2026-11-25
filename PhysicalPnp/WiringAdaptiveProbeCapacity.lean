import PhysicalPnp.WiringAdaptiveProbe
import Mathlib.Data.Fintype.Perm

/-! Exact serial query trees allow a new row-weight function and a new trial at
every response history. A tree may stop early. The observer has unrestricted
local computation and receives only the digits from the installed dial. -/
namespace PhysicalPnp.WiringAdaptiveProbe

open SharingCircle (Order word)

inductive Protocol (α : Type) : ℕ → Type
  | stop {t : ℕ} (answer : α) : Protocol α t
  | ask {t : ℕ} (setting : Setting) (next : Digit → Protocol α t) : Protocol α (t+1)

namespace Protocol

def run (P : Protocol α t) (meter : Setting → Digit) : α :=
  match P with
  | .stop a => a
  | .ask s next => (next (meter s)).run meter

/-- Unused positions after early stopping are padded with zero. -/
def history (P : Protocol α t) (meter : Setting → Digit) : Fin t → Digit :=
  match P with
  | .stop _ => fun _ => 0
  | .ask s next => Fin.cons (meter s) ((next (meter s)).history meter)

def replay (P : Protocol α t) (record : Fin t → Digit) : α :=
  match P with
  | .stop a => a
  | .ask _ next => (next (record 0)).replay (Fin.tail record)

theorem replay_history (P : Protocol α t) (meter : Setting → Digit) :
    P.replay (P.history meter) = P.run meter := by
  induction P with
  | stop => rfl
  | ask s next ih => simpa only [replay,history,Fin.cons_zero,Fin.tail_cons,run] using ih (meter s)

end Protocol

/-- On every represented canonical permutation the raw parser returns an
actual digit. The default extends the oracle to arbitrary binary strings. -/
def meter (w : Word) (s : Setting) : Digit := (read s w).getD 0

theorem meter_actual (rail p : Order n) (s : Setting) :
    read s (word rail p)=some (meter (word rail p) s) := by simp [meter,read_word]

/-- Count only permutations whose output the observer identifies correctly. -/
def identified (rail : Order n) (P : Protocol (Order n) t) : Finset (Order n) :=
  Finset.univ.filter (fun p => P.run (meter (word rail p))=p)

theorem identified_le (rail : Order n) (P : Protocol (Order n) t) :
    (identified rail P).card ≤ 9^t := by
  let record (p : ↥(identified rail P)) := P.history (meter (word rail p.val))
  have dec (p : ↥(identified rail P)) : P.replay (record p) = p.val :=
    (P.replay_history _).trans (Finset.mem_filter.mp p.property).2
  have inj : Function.Injective record := fun x y h => Subtype.ext
    ((dec x).symm.trans ((congrArg P.replay h).trans (dec y)))
  simpa [Digit] using Fintype.card_le_of_injective _ inj

theorem history_injective (rail : Order n) (P : Protocol (Order n) t)
    (correct : ∀ p, P.run (meter (word rail p))=p) :
    Function.Injective (fun p => P.history (meter (word rail p))) := by
  intro p q h
  simpa only [P.replay_history,correct] using congrArg P.replay h

/-- Every one of the counted histories is realized on an actual raw word
with the same public rail. Early stopping cannot supply an extra symbol. -/
theorem attained (rail : Order n) (P : Protocol (Order n) t)
    (correct : ∀ p, P.run (meter (word rail p))=p) :
    (Finset.univ.image (fun p => P.history (meter (word rail p)))).card = n.factorial := by
  rw [Finset.card_image_of_injective _ (history_injective rail P correct)]
  simp [Order,Fintype.card_perm]

theorem identification_capacity (rail : Order n) (P : Protocol (Order n) t)
    (correct : ∀ p, P.run (meter (word rail p))=p) : n.factorial ≤ 9^t := by
  simpa [Order,Digit,Fintype.card_perm] using Fintype.card_le_of_injective _ (history_injective rail P correct)

end PhysicalPnp.WiringAdaptiveProbe
