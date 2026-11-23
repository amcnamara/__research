import PhysicalPnp.PhysicalHashQueries
import PhysicalPnp.PinHashDecode

/-! A fixed nonadaptive plan with a public multiplicity cap recovers every
accepting bounded word. Its algebraic filters are emitted from ordinary data. -/

namespace PhysicalPnp.SparseWitnessExperiments

open Std.Sat
open PinHashSearch (modulus Test)
open PhysicalHashQueries (modelPool reply)

def models (f : CNF (Fin d)) (r : ℕ) := PinHashSearch.recover (p := modulus d r) (reply f)

theorem models_subset (f : CNF (Fin d)) (r : ℕ) : models f r ⊆ modelPool f := by
  unfold models
  rw [funext (PhysicalHashQueries.reply_eq f)]
  exact PinHashSearch.recover_subset _

theorem models_exact (f : CNF (Fin d)) (r : ℕ) (few : (modelPool f).card ≤ r) : models f r = modelPool f := by
  unfold models
  rw [funext (PhysicalHashQueries.reply_eq f)]
  exact PinHashSearch.uniform_recovery _ _ _ few

private def decode (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (a : Fin (HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)) → Bool) : Finset Word :=
  if h : (ParsimoniousCNF.verifierCNF V x w t).eval a = true then
    {Thermal.word ((ParsimoniousCNF.verifierModelsEquiv V x w t total) ⟨a,h⟩).val} else ∅

/-- A final public formula check also works when an external detector supplies
an arbitrary table. Only the p² candidate buckets enter the decoder. -/
def words (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    {p : ℕ} [NeZero p]
    (detector : Test (HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)) p → Bool) : Finset Word :=
  (PinHashSearch.recover detector).biUnion (decode V x w t total)

theorem sound (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    {p : ℕ} [NeZero p] (detector : Test _ p → Bool) (z : Word) (member : z ∈ words V x w t total detector) :
    z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true := by
  obtain ⟨a,_,ok⟩ := Finset.mem_biUnion.mp member
  unfold decode at ok
  split at ok
  · rename_i yes
    let c := (ParsimoniousCNF.verifierModelsEquiv V x w t total) ⟨a,yes⟩
    have same : z = Thermal.word c.val := Finset.mem_singleton.mp ok
    exact same ▸ ⟨Thermal.word_bound _,c.property⟩
  · simp at ok

theorem all_words (V : Machine) (x : Word) (w t r : ℕ) (total : Thermal.TotalAt V x w t)
    (few : Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ r) (z : Word) :
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    let f := ParsimoniousCNF.verifierCNF V x w t
    z ∈ words V x w t total (reply (p := modulus d r) f) ↔
      z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true := by
  dsimp only
  refine ⟨sound V x w t total _ z,?_⟩
  rintro ⟨bound,accept⟩
  let f := ParsimoniousCNF.verifierCNF V x w t
  let c : Thermal.AcceptingCertificates V x w t := ⟨Thermal.encodeWord z bound, by simpa using accept⟩
  let E := ParsimoniousCNF.verifierModelsEquiv V x w t total
  let a := E.symm c
  have present : a.val ∈ models f r := by
    rw [models_exact f r (by rwa [PhysicalHashQueries.verifier_count V x w t total])]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property⟩
  refine Finset.mem_biUnion.mpr ⟨a.val,present,?_⟩
  simp only [decode, dif_pos a.property, Finset.mem_singleton]
  change z = Thermal.word (E a).val
  simp [a,c]

def experimentBits (d p records : ℕ) :=
  1+(2*(d+(d+1)*p).size+3)*(records+4+d*(p*8)+p*2)

theorem wire_size {d p : ℕ} [NeZero p] (f : CNF (Fin d)) (key : Test d p) :
    (HistoryCNF.serialize (PhysicalHashQueries.formula f key)).length ≤ experimentBits d p (LocalCNF.records f) := by
  apply (HistoryCNF.serialize_length _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (PhysicalHashQueries.description f key)) 1

/-- Count all framed requests, including the repeated base verifier and every
auxiliary transition and address. All are determined before any answers arrive. -/
theorem bank_traffic {d p : ℕ} [NeZero p] (f : CNF (Fin d)) :
    (((PinHashSearch.bank d p).map fun key => (HistoryCNF.serialize (PhysicalHashQueries.formula f key)).length).sum)
      ≤ p^2*(2*d+1)*experimentBits d p (LocalCNF.records f) := by
  rw [← PinHashSearch.bank_length d p]
  generalize PinHashSearch.bank d p = plan
  induction plan with
  | nil => simp
  | cons key rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := wire_size f key
    omega

end PhysicalPnp.SparseWitnessExperiments
