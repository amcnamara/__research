import PhysicalPnp.FiniteFilterCNF
import PhysicalPnp.PinHashSearch
import PhysicalPnp.IsingPinnedFeasibility

/-! Compile each polynomial evaluation bucket into a concrete bounded local
experiment. The construction never lists the hidden witnesses. -/

namespace PhysicalPnp.PhysicalHashQueries

open Std.Sat PinHashSearch

def accumulator {p : ℕ} [NeZero p] (d : ℕ) (a b : ZMod p) : FiniteFilterCNF.Filter d p where
  start := (ZMod.finEquiv p).symm 0
  next i state bit := (ZMod.finEquiv p).symm ((ZMod.finEquiv p) state + if bit then a^i.val else 0)
  accept state := decide ((ZMod.finEquiv p) state = b)

def partialValue {p d : ℕ} (a : ZMod p) (x : Fin d → Bool) (r : Fin (d+1)) : ZMod p :=
  ∑ j : Fin r.val, if x ⟨j.val, by have := j.isLt; have := r.isLt; omega⟩ then a^j.val else 0

theorem partial_step {p d : ℕ} (a : ZMod p) (x : Fin d → Bool) (i : Fin d) :
    partialValue a x i.succ = partialValue a x i.castSucc + if x i then a^i.val else 0 := by
  unfold partialValue
  exact Fin.sum_univ_castSucc _

theorem path_value {p d : ℕ} [NeZero p] (a b : ZMod p) (x : Fin d → Bool) (r : Fin (d+1)) :
    (ZMod.finEquiv p) (FiniteFilterCNF.path (accumulator d a b) x r) = partialValue a x r := by
  induction r using Fin.induction with
  | zero => simp [FiniteFilterCNF.path_zero, accumulator, partialValue]
  | succ i ih =>
    rw [FiniteFilterCNF.path_succ, partial_step, ← ih]
    exact (ZMod.finEquiv p).apply_symm_apply _

theorem verdict {p d : ℕ} [NeZero p] (a b : ZMod p) (x : Fin d → Bool) :
    FiniteFilterCNF.verdict (accumulator d a b) x = decide (hash a x = b) := by
  change decide ((ZMod.finEquiv p) (FiniteFilterCNF.path _ _ (Fin.last d)) = b) = _
  rw [path_value]
  rfl

def withBit (f : CNF (Fin d)) : Option (Fin d × Bool) → CNF (Fin d)
  | none => f
  | some v => f ++ [[v]]

theorem withBit_correct (f : CNF (Fin d)) (key : Option (Fin d × Bool)) (x : Fin d → Bool) :
    (withBit f key).eval x = true ↔ f.eval x = true ∧ bitTest key x = true := by
  cases key with
  | none => simp [withBit,bitTest]
  | some v =>
    rcases v with ⟨i,b⟩
    simp [withBit, bitTest, CNF.eval_cons, CNF.Clause.eval_cons]

def formula {p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :=
  FiniteFilterCNF.formula (withBit f key.2) (accumulator d key.1.1 key.1.2)

theorem formula_correct {p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :
    (∃ a, (formula f key).eval a = true) ↔ ∃ x, f.eval x = true ∧ accepts key x = true := by
  simp only [formula,FiniteFilterCNF.satisfiable,withBit_correct,verdict,accepts,Bool.and_eq_true]
  exact exists_congr fun _ => ⟨fun ⟨⟨f,b⟩,h⟩ => ⟨f,h,b⟩, fun ⟨f,h,b⟩ => ⟨⟨f,b⟩,h⟩⟩

theorem description {p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :
    LocalCNF.records (formula f key) ≤ LocalCNF.records f+4+d*(p*8)+p*2 := by
  have base : LocalCNF.records (withBit f key.2) ≤ LocalCNF.records f + 2 := by
    cases k : key.2 with
    | none => simp [withBit]
    | some v => simp [withBit, LocalCNF.records_append, LocalCNF.records]
  exact (FiniteFilterCNF.record_bound _ _).trans (by omega)

/-- The physical predicate is the existence of an improving state on the
emitted two-track network. Finite enumeration implements its Boolean semantics. -/
def reply {p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :=
  IsingPinnedFeasibility.query (formula f key) fun _ => none

def modelPool (f : CNF (Fin d)) : Finset (Transmission.Word d) :=
  Finset.univ.filter fun x => f.eval x

theorem reply_eq {p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :
    reply f key = responses (modelPool f) key := by
  apply Bool.eq_iff_iff.mpr
  have source : reply f key = true ↔ ∃ a, (formula f key).eval a = true := by
    rw [reply, IsingPinnedFeasibility.query_iff]
    exact ⟨fun ⟨m,_⟩ => ⟨m.val,m.property⟩, fun ⟨a,ok⟩ => ⟨⟨a,ok⟩,by simp [IsingPinnedFeasibility.Matches]⟩⟩
  rw [source,formula_correct]
  simp [responses,PinBatchSearch.reply,Finset.Nonempty,mask,modelPool]

theorem model_count (f : CNF (Fin d)) : (modelPool f).card = Fintype.card (ParsimoniousCNF.Models f) := by
  simp [modelPool, ParsimoniousCNF.Models, Fintype.card_subtype]

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (modelPool (ParsimoniousCNF.verifierCNF V x w t)).card = Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  (model_count _).trans (ParsimoniousCNF.model_count V x w t total)

end PhysicalPnp.PhysicalHashQueries
