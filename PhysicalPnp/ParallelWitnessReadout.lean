import PhysicalPnp.ConditionalIsolation
import PhysicalPnp.IsingPinnedFeasibility

/-! An input-length isolation table turns simultaneous physical feasibility
bits into a checkable witness even at unrestricted multiplicity. -/

namespace PhysicalPnp.ParallelWitnessReadout

open Std.Sat WitnessIsolation
open IsingPinnedFeasibility (query Matches)

abbrev Slot (n d : ℕ) := Fin (d+3) × Fin (8*(n+1))

def slots (n d : ℕ) : List (Slot n d) :=
  (List.finRange (d+3)).flatMap fun k => (List.finRange (8*(n+1))).map fun j => (k,j)

@[simp] theorem all_slots (s : Slot n d) : s ∈ slots n d := by simp [slots]

@[simp] theorem slot_count (n d : ℕ) : (slots n d).length = (d+3)*(8*(n+1)) := by
  simp [slots, List.length_flatMap, Nat.mul_comm]

/-- All coordinates in one row use the same filtered network. Each experiment
pins a single address on that network. -/
def coordReply (f : CNF (Fin d)) (h : Seed d k) (i : Fin d) : Bool :=
  query (filteredCNF f h) fun j => if j = numbering d k (.inl i) then some true else none

theorem coord_iff (f : CNF (Fin d)) (h : Seed d k) (i : Fin d) :
    coordReply f h i = true ↔ ∃ y ∈ survivors (modelSet f) h, i ∈ y := by
  let E := filterModelsEquiv f h
  have co (m : ParsimoniousCNF.Models (filteredCNF f h)) :
      asBits (E m).val i = m.val (numbering d k (.inl i)) := by
    change asBits (fromBits _) i = _
    simp
  have pins (a : Fin (d+k*(d+1)) → Bool) :
      Matches (fun j => if j = numbering d k (.inl i) then some true else none) a ↔
        a (numbering d k (.inl i)) = true := by
    constructor
    · intro ok
      exact ok _ true (if_pos rfl)
    · intro yes j b pin
      dsimp only at pin
      split at pin
      · rename_i eq
        cases eq
        simpa using (Option.some.inj pin) ▸ yes
      · contradiction
  simp only [coordReply, IsingPinnedFeasibility.query_iff, pins]
  constructor
  · rintro ⟨m,bit⟩
    exact ⟨(E m).val,(E m).property, of_decide_eq_true ((co m).trans bit)⟩
  · rintro ⟨y,mem,bit⟩
    let u : ↥(survivors (modelSet f) h) := ⟨y,mem⟩
    refine ⟨E.symm u,(co _).symm.trans ?_⟩
    simpa [u,asBits] using bit

theorem singleton_row (f : CNF (Fin d)) (h : Seed d k) (one : (survivors (modelSet f) h).card = 1) :
    f.eval (coordReply f h) = true := by
  obtain ⟨y,eq⟩ := Finset.card_eq_one.mp one
  have full : y ∈ survivors (modelSet f) h := eq ▸ Finset.mem_singleton_self y
  have yes : f.eval (asBits y) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp full).1).2
  have recovered : coordReply f h = asBits y := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [coord_iff, eq, asBits]
  rwa [recovered]

def firstModel (f : CNF (Fin d)) (response : α → Fin d → Bool) : List α → Option (ParsimoniousCNF.Models f)
  | [] => none
  | row :: rest => if yes : f.eval (response row) = true then some ⟨response row,yes⟩ else firstModel f response rest

theorem firstModel_iff (f : CNF (Fin d)) (response : α → Fin d → Bool) (rows : List α) :
    (firstModel f response rows).isSome = true ↔ ∃ row ∈ rows, f.eval (response row) = true := by
  induction rows with
  | nil => simp [firstModel]
  | cons row rest ih =>
    by_cases yes : f.eval (response row) = true <;> simp [firstModel,yes,ih]

def bank (f : CNF (Fin d)) (table : WitnessFilters.Advice n d) (s : Slot n d) : Fin d → Bool :=
  coordReply f (table s.1 s.2)

theorem calibrated (family : ConditionalIsolation.Bits n → CNF (Fin d)) (x : ConditionalIsolation.Bits n) :
    let table := ConditionalIsolation.filterTable fun y => modelSet (family y)
    let response := bank (family x) table
    (firstModel (family x) response (slots n d)).isSome = true ↔ ∃ a, (family x).eval a = true := by
  dsimp only
  rw [firstModel_iff]
  constructor
  · rintro ⟨s,_,yes⟩
    exact ⟨_,yes⟩
  · intro yes
    obtain ⟨k,i,unique⟩ := ConditionalIsolation.filterTable_isolates (fun y => modelSet (family y)) x
      ((modelSet_nonempty _).mpr yes)
    exact ⟨(k,i),all_slots _,singleton_row _ _ unique⟩

theorem number_of_probes (n d : ℕ) : Fintype.card (Slot n d × Fin d) = (d+3)*(8*(n+1))*d := by
  simp [Slot]

/-- The same advice table serves every public input of length n and every coordinate
experiment can be chosen before the first reply. Original verification checks the result. -/
def recover (V : Machine) (n w t : ℕ) (x : ConditionalIsolation.Bits n)
    (total : Thermal.TotalAt V (List.ofFn x) w t) : Option (Thermal.AcceptingCertificates V (List.ofFn x) w t) :=
  let f := ParsimoniousCNF.verifierCNF V (List.ofFn x) w t
  let rows := bank f (ConditionalIsolation.compiledTable V n w t)
  (firstModel f rows (slots n _)).map (ParsimoniousCNF.verifierModelsEquiv V (List.ofFn x) w t total)

theorem recover_iff (V : Machine) (n w t : ℕ) (x : ConditionalIsolation.Bits n)
    (total : Thermal.TotalAt V (List.ofFn x) w t) :
    (recover V n w t x total).isSome = true ↔ Thermal.Accepts V (List.ofFn x) w t := by
  unfold Thermal.Accepts
  rw [← ParsimoniousCNF.verifierCNF_sat_iff V _ w t total]
  simpa only [recover, ConditionalIsolation.compiledTable, Option.isSome_map'] using
    calibrated (fun y => ParsimoniousCNF.verifierCNF V (List.ofFn y) w t) x

end PhysicalPnp.ParallelWitnessReadout
