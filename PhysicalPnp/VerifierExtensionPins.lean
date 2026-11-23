import PhysicalPnp.WordExtensionSearch
import PhysicalPnp.ParsimoniousCNF

/-! Two presence-track endpoints and the supplied data prefix select exactly the
bounded certificates requested by an extension experiment. -/

namespace PhysicalPnp.VerifierExtensionPins

open WordExtensionSearch (Query Valid Hit)
open HistoryCNF (Var variableCount numbering present dataBit)
open Std.Sat

def lengthPin (k : ℕ) (i : Fin w) : Option Bool :=
  if i.val+1 = k then some true else if i.val = k then some false else none

def namedPins (q : Query) : Var s w d → Option Bool :=
  Sum.elim (lengthPin q.size) (Sum.elim (fun i => q.pre[i.val]?) (fun _ => none))

def pins (s w d : ℕ) (q : Query) : Fin (variableCount s w d) → Option Bool :=
  namedPins q ∘ (numbering s w d).symm

def Agrees (p : α → Option Bool) (a : α → Bool) := ∀ i b, p i = some b → a i = b

theorem length_test {k : ℕ} (bound : k ≤ w) (c : Fin (w+1)) :
    Agrees (lengthPin k) (HistoryCNF.active c) ↔ c.val = k := by
  constructor
  · intro h
    have lo : k ≤ c.val := by
      cases k with
      | zero => omega
      | succ j =>
        let i : Fin w := ⟨j, by omega⟩
        have := h i true (by simp [lengthPin, i])
        simpa [HistoryCNF.active, i] using this
    by_cases room : k < w
    · let i : Fin w := ⟨k, room⟩
      have hi := h i false (by simp [lengthPin, i])
      simp [HistoryCNF.active, i] at hi
      omega
    · have := c.isLt
      omega
  · rintro rfl i b h
    unfold lengthPin at h
    split at h
    · rename_i eq
      have lt : i.val < c.val := by omega
      simpa [HistoryCNF.active, lt] using h
    · split at h
      · rename_i eq
        simpa [HistoryCNF.active, eq] using h
      · contradiction

private theorem digit_test {p : Word} (c : Thermal.Certificate w) (bound : p.length ≤ c.1.val) :
    Agrees (fun (i : Fin w) => p[i.val]?)
      (fun i => if h : i.val < c.1.val then c.2 ⟨i.val,h⟩ else false) ↔
      p <+: Thermal.word c := by
  have wordSize : (Thermal.word c).length = c.1.val := by simp [Thermal.word]
  constructor
  · intro h
    apply List.isPrefix_iff_getElem.mpr
    refine ⟨by omega, fun j hj => ?_⟩
    have inside : j < c.1.val := hj.trans_le bound
    let i : Fin w := ⟨j, by have := c.1.isLt; omega⟩
    have bit := h i p[j] (by simp [i, hj])
    simpa [i, inside, Thermal.word] using bit.symm
  · intro pre i b pin
    obtain ⟨pos, eqBit⟩ := List.getElem?_eq_some_iff.mp pin
    have inside := pos.trans_le bound
    have eq := pre.getElem pos
    simpa [inside, Thermal.word, ← eqBit] using eq.symm

theorem assignment_test (D : LocalDevice) (e : D.State ≃ Fin s) (x : Word) (d : ℕ)
    (c : Thermal.Certificate w) (q : Query) (legal : Valid w q) :
    Agrees (namedPins q) (ParsimoniousCNF.assignment D e x d c) ↔
      (Thermal.word c).length = q.size ∧ q.pre <+: Thermal.word c := by
  have len : (Thermal.word c).length = c.1.val := by simp [Thermal.word]
  constructor
  · intro h
    have flags : Agrees (lengthPin q.size) (HistoryCNF.active c.1) :=
      fun i => h (present i)
    have boundary := (length_test legal.2 c.1).mp flags
    exact ⟨len.trans boundary, (digit_test c (boundary.symm ▸ legal.1)).mp
      (fun i => h (dataBit i))⟩
  · rintro ⟨size,pre⟩
    have boundary := len.symm.trans size
    have flags := (length_test legal.2 c.1).mpr boundary
    have data := (digit_test c (boundary.symm ▸ legal.1)).mpr pre
    rintro (i | (i | j)) b pin
    · exact flags i b pin
    · exact data i b pin
    · contradiction

theorem model_test (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (c : Thermal.AcceptingCertificates V x w t) (q : Query) (legal : Valid w q) :
    Agrees (pins (HistoryCNF.siteCount V) w (t+t+1) q)
      ((ParsimoniousCNF.verifierModelsEquiv V x w t total).symm c).val ↔
      (Thermal.word c.val).length = q.size ∧ q.pre <+: Thermal.word c.val := by
  rw [← assignment_test V.device (HistoryCNF.siteIndex V) x (t+t+1) c.val q legal]
  let num := numbering (HistoryCNF.siteCount V) w (t+t+1)
  let a := ParsimoniousCNF.assignment V.device (HistoryCNF.siteIndex V) x (t+t+1) c.val
  change Agrees (namedPins q ∘ num.symm) (a ∘ num.symm) ↔ Agrees (namedPins q) a
  constructor
  · intro h i
    simpa using h (num i)
  · exact fun h i => h (num.symm i)

def acceptsWord (V : Machine) (x : Word) (t : ℕ) (z : Word) : Prop :=
  (V.run (V.initial x z) t).control = .halt true

theorem models_iff_hit (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (q : Query) (legal : Valid w q) :
    (∃ a : ParsimoniousCNF.Models (ParsimoniousCNF.verifierCNF V x w t),
      Agrees (pins (HistoryCNF.siteCount V) w (t+t+1) q) a.val) ↔ Hit (acceptsWord V x t) q := by
  let eqv := ParsimoniousCNF.verifierModelsEquiv V x w t total
  constructor
  · rintro ⟨a, agrees⟩
    let c := eqv a
    have same : eqv.symm c = a := eqv.symm_apply_apply a
    obtain ⟨size,tail,word⟩ := (model_test V x w t total c q legal).mp (same.symm ▸ agrees)
    exact ⟨tail, word ▸ size, word ▸ c.property⟩
  · rintro ⟨tail,size,ok⟩
    let z := q.pre ++ tail
    have bound : z.length ≤ w := size ▸ legal.2
    let c : Thermal.AcceptingCertificates V x w t := ⟨Thermal.encodeWord z bound, by simpa [acceptsWord] using ok⟩
    refine ⟨eqv.symm c,(model_test V x w t total c q legal).mpr ?_⟩
    change (Thermal.word (Thermal.encodeWord z bound)).length = q.size ∧ q.pre <+: Thermal.word (Thermal.encodeWord z bound)
    rw [Thermal.word_encode]
    exact ⟨size, ⟨tail,rfl⟩⟩

end PhysicalPnp.VerifierExtensionPins
