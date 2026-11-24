import PhysicalPnp.FixedSearchNative
import PhysicalPnp.FixedSearchObservation

/-! One ordinary output probe is sufficient to recognize SAT from this
specific canonical total witness function. A valid selection mask starts
with an unmarked framing bit. On a file with no valid extension the
canonical branch rule writes a one at every position. -/
namespace PhysicalPnp.FixedSearchNative

open FixedSearchPrefix

def firstZero (w : Word) : Bool := w[0]? == some false

private theorem bad_run (t : BinarySATGrammar.Tape) :
    BinarySATGrammar.run .bad t = .bad := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem framing_bit (x w : Word) (hit : BinarySATVerifier.accepts x w = true) :
    firstZero w = true := by
  have well := ((BinarySATMembership.accepts_iff x w).mp hit).2.1
  cases x with
  | nil => simp [BinarySATGrammar.valid] at well
  | cons x xs =>
    cases w with
    | nil => simp [BinarySATGrammar.valid] at well
    | cons m ms =>
      cases m with
      | false => rfl
      | true =>
        change decide (BinarySATGrammar.run .bad (xs.zip ms) = .done) = true at well
        simp [bad_run] at well

theorem no_mask (x : Word) (no : HistoryCNF.binarySATLanguage x = false) :
    mask x = List.replicate x.length true := by
  have missing (p : Word) : language (encode x p) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨w,len,_,hit⟩ := (query_iff x p).mp yes
    have extendsEmpty := (query_iff x []).mpr ⟨w,len,by simp,hit⟩
    simp [empty_prefix,no] at extendsEmpty
  have extendNo (k : ℕ) (p : Word) : extend language x p k = p ++ List.replicate k true := by
    induction k generalizing p with
    | zero => simp [extend]
    | succ k ih =>
      simp only [extend,choice,missing,Bool.not_false,ih,List.append_assoc,List.singleton_append,List.replicate_succ]
  exact extendNo x.length []

theorem read_mask (x : Word) : firstZero (mask x) = HistoryCNF.binarySATLanguage x := by
  cases yes : HistoryCNF.binarySATLanguage x with
  | false =>
    rw [no_mask x yes]
    cases x <;> rfl
  | true => exact framing_bit x (mask x) ((mask_checked x).trans yes)

theorem firstZero_inP : InP firstZero :=
  ⟨FixedSearch.probe 0 (some false),1,fun w => by simpa [firstZero] using FixedSearch.probe_halts 0 (some false) w⟩

/-- An ordinary polynomial-time writer for this one fixed total binary
function exists exactly if P equals NP. The complete output tape and head
position are the public transducer interface. -/
theorem writes_mask_iff : MachineReduction.Writes mask ↔ PEqualsNP := by
  refine ⟨fun writer => HistoryWriter.Reduction.raw_sat_iff.mp ?_,writes_of_equal⟩
  have same : HistoryCNF.binarySATLanguage = firstZero ∘ mask := funext fun x => (read_mask x).symm
  rw [same]
  exact MachineReduction.pullback mask writer firstZero_inP

end PhysicalPnp.FixedSearchNative
