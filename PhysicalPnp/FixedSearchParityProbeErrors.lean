import PhysicalPnp.FixedSearchParityProbe
import PhysicalPnp.FixedSearchParityBlind
import PhysicalPnp.QuantumRawParityPairsLayout

/-! Apply unread-sign pairing to the timed guest's actual SAT verdict.
Each sign vector spells a distinct binary input file. -/
namespace PhysicalPnp.FixedSearch.ParityProbe

open QuantumRawParity (Bits word)

def reader (tab : Program.Table) (u m : ℕ) : ParityBlind.Reader m where
  seen := observed tab u
  reply x := Program.answer tab u (word x)
  stable := stable tab u

def failures (tab : Program.Table) (u m : ℕ) : Finset (Bits m) :=
  Finset.univ.filter (fun x => Program.answer tab u (word x) ≠ HistoryCNF.binarySATLanguage (word x))

private theorem errors_eq (tab : Program.Table) (u m : ℕ) :
    ParityBlind.errors (reader tab u m) = failures tab u m := by
  simp only [ParityBlind.errors, reader, failures, QuantumRawParity.decision]

/-- At any timeout, exactly half of the guests' incomplete reads give the wrong SAT decision. -/
theorem half_on_incomplete (tab : Program.Table) (u m : ℕ) :
    let short := ParityBlind.incomplete (reader tab u m)
    2 * (short.filter (fun x => Program.answer tab u (word x) ≠ HistoryCNF.binarySATLanguage (word x))).card =
      short.card := by
  simpa only [QuantumRawParity.decision] using ParityBlind.incomplete_exact (reader tab u m)

/-- This bound has no time limit if each run leaves at least one independent sign unseen. -/
theorem half_when_sparse (tab : Program.Table) (u m : ℕ)
    (short : ∀ x : Bits m, observed tab u x ≠ Finset.univ) : 2 * (failures tab u m).card = 2^m := by
  rw [← errors_eq]
  exact ParityBlind.all_miss _ short

theorem half_before (tab : Program.Table) (u m : ℕ) (short : u < m) :
    2 * (failures tab u m).card = 2^m := by
  rw [← errors_eq]
  exact ParityBlind.all_miss_of_card _ (fun x => (card_le tab u x).trans_lt short)

theorem correct_reads_all (tab : Program.Table) (u m : ℕ)
    (correct : ∀ x : Bits m, Program.answer tab u (word x) = HistoryCNF.binarySATLanguage (word x))
    (x : Bits m) : observed tab u x = Finset.univ := by
  by_contra short
  let R := reader tab u m
  have same := (ParityBlind.mate_record R x).2
  change Program.answer tab u (word (ParityBlind.mate R x)) = Program.answer tab u (word x) at same
  rw [correct, correct, QuantumRawParity.decision, QuantumRawParity.decision,
    ParityBlind.mate_parity R x short] at same
  cases h : ClauseOverlapLadder.total x <;> simp [h] at same

theorem correct_time (tab : Program.Table) (u m : ℕ)
    (correct : ∀ x : Bits m, Program.answer tab u (word x) = HistoryCNF.binarySATLanguage (word x)) :
    m ≤ u := by
  simpa only [correct_reads_all tab u m correct, Finset.card_univ, Fintype.card_fin] using
    card_le tab u (fun _ : Fin m => false)

/-- A public direct-sign address recovers each original coordinate from the serialized word. -/
theorem word_injective (m : ℕ) : Function.Injective (word (m:=m)) := by
  intro x y h
  funext i
  let addr := QuantumRawParityPairs.data i
  have atAddr (a : Bits m) : (word a)[addr.val]? = some (a i) := by
    have within : addr.val < (word a).length := addr.isLt.trans_le (QuantumRawParity.fixed_length a).ge
    rw [List.getElem?_eq_getElem within]
    exact congrArg some (QuantumRawParityPairs.data_read a i)
  exact Option.some.inj ((atAddr x).symm.trans ((congrArg (fun w : Word => w[addr.val]?) h).trans (atAddr y)))

def files (m : ℕ) : Finset Word := (Finset.univ : Finset (Bits m)).image word

theorem files_card (m : ℕ) : (files m).card = 2^m := by
  simp [files, Finset.card_image_of_injective _ (word_injective m), Bits]

/-- Count distinct failing original files, counting each physical spelling exactly once. -/
theorem failure_files (tab : Program.Table) (u m : ℕ) :
    ((files m).filter (fun w => Program.answer tab u w ≠ HistoryCNF.binarySATLanguage w)).card =
      (failures tab u m).card := by
  have heq : (files m).filter (fun w => Program.answer tab u w ≠ HistoryCNF.binarySATLanguage w) =
      (failures tab u m).image word := by
    ext w
    simp only [files, failures, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, wrong⟩
      exact ⟨x, wrong, rfl⟩
    · rintro ⟨x, wrong, rfl⟩
      exact ⟨⟨x, rfl⟩, wrong⟩
  rw [heq, Finset.card_image_of_injective _ (word_injective m)]

theorem half_files_before (tab : Program.Table) (u m : ℕ) (short : u < m) :
    2 * ((files m).filter (fun w => Program.answer tab u w ≠ HistoryCNF.binarySATLanguage w)).card =
      (files m).card := by
  rw [failure_files, files_card]
  exact half_before tab u m short

end PhysicalPnp.FixedSearch.ParityProbe
