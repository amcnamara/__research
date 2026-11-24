import PhysicalPnp.TourSwitchExactRows
import PhysicalPnp.TourSwitchPairedRank

/-! One-way exact readout of the paired switch choices. A signature records
the prefix bit of every shared pair. A prefix that already violated a pair
has one common rejecting row. Such a prefix exists exactly when both bits
of at least one pair belong to the sender. -/
namespace PhysicalPnp.TourSwitchPairedChannel

open TourSwitchPaired (Layout Pattern Vertex)
open TourSwitchLaneIndex (Block)
open TourSwitchExactRows (ClassicalExact MixedExact Table)

def HasWest (J : Layout m) : Prop := ∃ i, J.first i=true ∧ J.second i=true

instance (J : Layout m) : Decidable (HasWest J) := by unfold HasWest; infer_instance

def messages (J : Layout m) : ℕ := 2^(Fintype.card J.Shared)+(if HasWest J then 1 else 0)

abbrev Code (J : Layout m) := (J.Shared → Bool) ⊕ Fin (if HasWest J then 1 else 0)

theorem code_card (J : Layout m) : Fintype.card (Code J)=messages J := by
  simp only [Code,Fintype.card_sum,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,messages]

private theorem hasWest_of_bad (J : Layout m) (a : Pattern m) (bad : ¬J.westOK a) : HasWest J := by
  by_contra none
  exact bad (fun i h₁ h₂ => (none ⟨i,h₁,h₂⟩).elim)

def label (J : Layout m) (a : Pattern m) : Code J :=
  if h : J.westOK a then .inl (J.signature a)
  else .inr ⟨0,by simp [hasWest_of_bad J a h]⟩

def response (J : Layout m) : Code J → Pattern m → Bool
  | .inl s,b => decide (J.ok (J.duplicate s) b)
  | .inr _,_ => false

def target (J : Layout m) (a b : Pattern m) : Bool := decide (J.ok a b)

theorem response_label (J : Layout m) (a b : Pattern m) :
    response J (label J a) b=target J a b := by
  by_cases good : J.westOK a <;>
    simp [target,label,response,good,TourSwitchPaired.separated J a b]

private theorem duplicate_good (J : Layout m) (s : J.Shared → Bool) : J.westOK (J.duplicate s) :=
  ((TourSwitchPaired.separated J _ _).mp ((TourSwitchPaired.embedded J s (fun _ => false)).mpr (by simp))).1

private theorem signature_duplicate (J : Layout m) (s : J.Shared → Bool) :
    J.signature (J.duplicate s)=s := by
  funext i
  simp [Layout.signature,Layout.duplicate,Layout.extend,i.property]

private theorem one_reject (J : Layout m) (r r' : Fin (if HasWest J then 1 else 0)) : r=r' := by
  apply Fin.ext
  have bound : (if HasWest J then 1 else 0 : ℕ)≤1 := by split <;> decide
  have := r.isLt
  have := r'.isLt
  omega

theorem label_onto (J : Layout m) : Function.Surjective (label J) := by
  intro code
  cases code with
  | inl s => exact ⟨J.duplicate s,by simp [label,duplicate_good,signature_duplicate]⟩
  | inr r =>
    have west : HasWest J := by
      by_contra none
      have bound := r.isLt
      simp [none] at bound
    obtain ⟨i,first,second⟩ := west
    let allOn : Pattern m := (fun _ => true,fun _ => true)
    have bad : ¬J.westOK allOn := fun ok => Bool.noConfusion (ok i first second rfl)
    exact ⟨allOn,by simp only [label,dif_neg bad,Sum.inr.injEq]; exact one_reject J _ _⟩

/-- A single marked shared pair reads the complement of its prefix bit. -/
def probe (J : Layout m) (i : J.Shared) : Pattern m := J.duplicate (fun j => decide (j=i))

theorem probe_bit (J : Layout m) (s : J.Shared → Bool) (i : J.Shared) :
    response J (.inl s) (probe J i) = !s i := by
  apply Bool.eq_iff_iff.mpr
  simp only [response,probe,decide_eq_true_eq,TourSwitchPaired.embedded,Bool.not_eq_true']
  constructor
  · intro good
    cases hit : s i with
    | false => rfl
    | true => simpa using good i hit
  · intro zero j live
    by_cases h : j=i
    · subst j
      simp [zero] at live
    · exact decide_eq_false h

private theorem empty_accepts (J : Layout m) (s : J.Shared → Bool) :
    response J (.inl s) (J.duplicate (fun _ => false))=true := by
  simp [response,TourSwitchPaired.embedded]

theorem separates (J : Layout m) (p q : Code J) (different : p≠q) :
    ∃ b, response J p b≠response J q b := by
  cases p with
  | inl s =>
    cases q with
    | inl t =>
      obtain ⟨i,ne⟩ : ∃ i, s i≠t i := by
        by_contra! all
        exact different (congrArg Sum.inl (funext all))
      refine ⟨probe J i,?_⟩
      simp only [probe_bit]
      intro eq
      exact ne (by simpa only [Bool.not_not] using congrArg Bool.not eq)
    | inr _ => exact ⟨_,by rw [empty_accepts]; exact Ne.symm Bool.false_ne_true⟩
  | inr r =>
    cases q with
    | inl s => exact ⟨_,by rw [empty_accepts]; exact Bool.false_ne_true⟩
    | inr r' => exact (different (congrArg Sum.inr (one_reject J r r'))).elim

def table (J : Layout m) : Table (target J) (Code J) :=
  ⟨label J,response J,label_onto J,response_label J,separates J⟩

theorem row_count (J : Layout m) : Nat.card (Set.range (target J))=messages J := by
  rw [←Nat.card_congr (table J).rows,Nat.card_eq_fintype_card,code_card]

theorem classical_iff (J : Layout m) (Γ : Type*) [Fintype Γ] :
    ClassicalExact (target J) Γ ↔ messages J≤Fintype.card Γ := by
  rw [TourSwitchExactRows.classical_iff (table J),code_card]

theorem mixed_iff (J : Layout m) (H : Type*) [Fintype H] [DecidableEq H] :
    MixedExact (target J) H ↔ messages J≤Fintype.card H := by
  rw [TourSwitchExactRows.mixed_iff (table J),code_card]

/-- The actual candidate on the numbered graph, read by the finite orbit checker. -/
def raw (e : Fin n ≃ Vertex m) (J : Layout m) (a b : Pattern m) : Bool :=
  let p := TourSwitchPaired.successor e (J.join a b)
  (TourSwitchMerge.check (TourSwitchMerge.initial p)).value

theorem raw_eq (e : Fin n ≃ Vertex m) (J : Layout m) : raw e J=target J := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [raw,TourSwitchMerge.check_spec _ _ (TourSwitchMerge.initial_stores _),
    target,decide_eq_true_eq]
  exact TourSwitchPaired.successor_cycle e (J.join a b)

theorem raw_successor (m : ℕ) (J : Layout m) (a b : Pattern m) :
    let p := TourSwitchPaired.successor (TourSwitchPaired.number m).symm (J.join a b)
    TourSwitchParse.Cover (TourSwitchParse.matrix (TourSwitchPaired.Size m) (TourSwitchPaired.word m)) p ∧
      (raw (TourSwitchPaired.number m).symm J a b=true ↔ p.IsCycleOn Set.univ) := by
  dsimp only
  rw [TourSwitchPaired.word,TourSwitchWord.matrix_encode]
  exact ⟨TourSwitchPaired.successor_cover _ _,TourSwitchMerge.check_spec _ _ (TourSwitchMerge.initial_stores _)⟩

theorem raw_classical_iff (e : Fin n ≃ Vertex m) (J : Layout m) (Γ : Type*) [Fintype Γ] :
    ClassicalExact (raw e J) Γ ↔ messages J≤Fintype.card Γ := by rw [raw_eq,classical_iff]

theorem raw_mixed_iff (e : Fin n ≃ Vertex m) (J : Layout m) (H : Type*) [Fintype H] [DecidableEq H] :
    MixedExact (raw e J) H ↔ messages J≤Fintype.card H := by rw [raw_eq,mixed_iff]

/-- A distinct rejecting row uses one extra binary site even when the
number of shared pairs is zero. -/
def bitsNeeded (J : Layout m) : ℕ := Fintype.card J.Shared+(if HasWest J then 1 else 0)

theorem binary_capacity (J : Layout m) (w : ℕ) : messages J≤2^w ↔ bitsNeeded J≤w := by
  let h := Fintype.card J.Shared
  by_cases west : HasWest J
  · change 2^h+(if HasWest J then 1 else 0)≤2^w ↔ h+(if HasWest J then 1 else 0)≤w
    rw [if_pos west]
    constructor
    · intro room
      by_contra! small
      have below := Nat.pow_le_pow_right (by decide : 0<2) (show w≤h by omega)
      omega
    · intro room
      have one : 0<2^h := Nat.pow_pos (by decide : 0<2)
      have enough : 2^h+1≤2^(h+1) := by rw [pow_succ]; omega
      exact enough.trans (Nat.pow_le_pow_right (by decide) room)
  · simpa only [messages,bitsNeeded,if_neg west,Nat.add_zero] using
      (Nat.pow_le_pow_iff_right (a:=2) (n:=h) (m:=w) (by decide))

theorem raw_bits (e : Fin n ≃ Vertex m) (J : Layout m) (w : ℕ) :
    ClassicalExact (raw e J) (Fin w → Bool) ↔ bitsNeeded J≤w := by
  rw [raw_classical_iff,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,binary_capacity]

theorem raw_qubits (e : Fin n ≃ Vertex m) (J : Layout m) (w : ℕ) :
    MixedExact (raw e J) (Fin w → Bool) ↔ bitsNeeded J≤w := by
  rw [raw_mixed_iff,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,binary_capacity]

theorem blocked (m : ℕ) : messages (TourSwitchPaired.blockedOrder m)=2^(m+1) ∧
    bitsNeeded (TourSwitchPaired.blockedOrder m)=m+1 := by
  simp [messages,bitsNeeded,TourSwitchPaired.blocked_card,HasWest,TourSwitchPaired.blockedOrder]

theorem paired_le_three (m t : ℕ) : messages (TourSwitchPaired.pairedOrder m t)≤3 := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) (TourSwitchPaired.paired_card m t)
  unfold messages
  split <;> omega

/-- With at least two blocks, the third switch cut has one completed pair
and one shared pair. Both the two live signatures and the reject row occur. -/
theorem paired_three (m : ℕ) : messages (TourSwitchPaired.pairedOrder (m+1) 3)=3 ∧
    bitsNeeded (TourSwitchPaired.pairedOrder (m+1) 3)=2 := by
  let J := TourSwitchPaired.pairedOrder (m+1) 3
  have west : HasWest J := ⟨0,by simp [J,TourSwitchPaired.pairedOrder]⟩
  have splitPair : Nonempty J.Shared := ⟨⟨⟨1,by omega⟩,by change decide (2*1<3)≠decide (2*1+1<3); decide⟩⟩
  have shared : Fintype.card J.Shared=1 :=
    Nat.le_antisymm (TourSwitchPaired.paired_card _ _) (Fintype.card_pos_iff.mpr splitPair)
  change messages J=3 ∧ bitsNeeded J=2
  simp [messages,bitsNeeded,shared,west]

end PhysicalPnp.TourSwitchPairedChannel
