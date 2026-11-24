import PhysicalPnp.TourSwitchRegularizationRun
import PhysicalPnp.TourSwitchRawBranch

/-! A total executable word-to-word transformation. The source convention
rejects malformed, empty, loopy, or degree-greater-than-two inputs. The
target word always has an admitted exact-degree shape. -/
namespace PhysicalPnp.TourSwitchRegularization

open TourSwitchWord (square encode)
open TourSwitchParse (matrix Regular)

def Admitted (A : Board n) : Prop := 0<n ∧ (∀i,A i i=false) ∧ Bounded A

instance (A : Board n) : Decidable (Admitted A) := by unfold Admitted Bounded; infer_instance

def Source (bits : Word) : Prop :=
  ∃n,bits.length=n*n ∧ Admitted (matrix n bits) ∧ HasTour (matrix n bits)

def reduceWord (bits : Word) : Word :=
  match square bits.length with
  | none => encode no.board
  | some n =>
    let data := bits.toArray
    let table := tabulate (TourSwitchParse.bytes n data)
    let A := lookup table
    if Admitted A then word A else encode no.board

private theorem rejected_shape (bits : Word) (h : square bits.length=none) :
    reduceWord bits=encode no.board := by simp [reduceWord,h]

private theorem square_output (bits : Word) (h : square bits.length=some n) :
    reduceWord bits=if Admitted (matrix n bits) then word (matrix n bits) else encode no.board := by
  simp only [reduceWord,h,lookup_tabulate]
  rfl

theorem word_iff (A : Board n) (bound : Bounded A) :
    (TourSwitchRawBranch.solve (word A)).isSome=true ↔ HasTour A := by
  rw [word,TourSwitchRawBranch.solve_encode]
  exact and_iff_right (run_spec n A bound).1 |>.trans (run_spec n A bound).2.1

private theorem reject : (TourSwitchRawBranch.solve (encode no.board)).isSome=false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => no_tour ((TourSwitchRawBranch.solve_encode _).mp h).2

private theorem source_at (bits : Word) (found : square bits.length=some n) :
    Source bits ↔ Admitted (matrix n bits) ∧ HasTour (matrix n bits) := by
  constructor
  · rintro ⟨k,shape,valid,tour⟩
    have same := (Option.some.inj (found.symm.trans ((TourSwitchWord.square_iff _ _).mpr shape.symm)))
    subst k
    exact ⟨valid,tour⟩
  · rintro ⟨valid,tour⟩
    exact ⟨n,((TourSwitchWord.square_iff _ _).mp found).symm,valid,tour⟩

theorem raw_iff (bits : Word) : (TourSwitchRawBranch.solve (reduceWord bits)).isSome=true ↔ Source bits := by
  cases found : square bits.length with
  | none =>
    rw [rejected_shape bits found,reject]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨n,shape,_,_⟩
    rw [(TourSwitchWord.square_iff _ _).mpr shape.symm] at found
    contradiction
  | some n =>
    rw [source_at bits found]
    by_cases ok : Admitted (matrix n bits)
    · rw [square_output bits found,if_pos ok,word_iff _ ok.2.2]
      simp [ok]
    · rw [square_output bits found,if_neg ok,reject]; simp [ok]

theorem encoded_iff (A : Board n) (admit : Admitted A) :
    (TourSwitchRawBranch.solve (reduceWord (encode A))).isSome=true ↔ HasTour A := by
  rw [raw_iff,source_at _ ((TourSwitchWord.square_iff _ n).mpr (TourSwitchWord.encode_length A).symm)]
  simp [admit]

private theorem no_word : (TourSwitchWord.decode (encode no.board)).isSome=true :=
  (TourSwitchWord.decode_iff _).mpr ⟨_,TourSwitchWord.encode_length _,by simpa using no_regular⟩

theorem always_regular (bits : Word) : (TourSwitchWord.decode (reduceWord bits)).isSome=true := by
  cases found : square bits.length with
  | none => rw [rejected_shape bits found]; exact no_word
  | some n =>
    by_cases ok : Admitted (matrix n bits)
    · rw [square_output bits found,if_pos ok]; exact word_regular _ ok.2.2
    · rw [square_output bits found,if_neg ok]; exact no_word

theorem raw_bits (bits : Word) : (reduceWord bits).length≤max 25 bits.length := by
  have small : (encode no.board).length≤max 25 bits.length := by
    rw [TourSwitchWord.encode_length]
    exact le_max_left ..
  cases found : square bits.length with
  | none => rw [rejected_shape bits found]; exact small
  | some n =>
    by_cases ok : Admitted (matrix n bits)
    · rw [square_output bits found,if_pos ok]
      apply (word_size _ ok.2.2).trans
      by_cases little : n≤5
      · rw [max_eq_left little]
        exact le_max_left ..
      · rw [max_eq_right (by omega : 5≤n),pow_two,(TourSwitchWord.square_iff _ _).mp found]
        exact le_max_right ..
    · rw [square_output bits found,if_neg ok]; exact small

end PhysicalPnp.TourSwitchRegularization
