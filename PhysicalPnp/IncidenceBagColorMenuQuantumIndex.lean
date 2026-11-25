import PhysicalPnp.TourSwitchLaneQuantum

/-! Exact retrieval of a late sign from a single finite complex register.
The sender may prepare any trace-one positive matrix before the coordinate
is chosen. The receiver's two outcomes are an arbitrary effect and its
positive complement. The register contains the entire sender-dependent
state available to the receiver, including any physically retained ancillary
system. No purification or pre-shared correlated register is supplied. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.QuantumIndex

open scoped Matrix ComplexOrder InnerProductSpace
open FixedSearchFingerprint (Effect mixedProbability)
open QuantumSearchMixedAdvice (Density spectral)
open QuantumSearchRegister (Memory)
open TourSwitchLaneQuantum (basisState detector basis_read separated)
open private one_mode zero_mode from PhysicalPnp.TourSwitchLaneQuantum

noncomputable section

abbrev Signs (k : ℕ) := Fin k→Bool

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The Born probability of output true reproduces each requested sign. -/
def Exact (send : Signs k→Density J) (read : Fin k→Effect J) : Prop :=
  ∀s i,mixedProbability (read i) (send s)=if s i then 1 else 0

/-- Every positive-weight mode of one message is orthogonal to every
positive-weight mode of another. The separating effect only reads a single
coordinate at which the signs differ. -/
theorem support_orthogonal {send : Signs k→Density J} {read : Fin k→Effect J}
    (ok : Exact send read) {s t : Signs k} (different : s≠t) (a b : J)
    (ha : 0<(spectral (send s)).weight a) (hb : 0<(spectral (send t)).weight b) :
    ⟪(spectral (send s)).ket a,(spectral (send t)).ket b⟫_ℂ=0 := by
  classical
  obtain ⟨i,apart⟩ : ∃i,s i≠t i := by by_contra! eq;exact different (funext eq)
  have sProb:=ok s i
  have tProb:=ok t i
  cases hs:s i <;> cases ht:t i <;> simp [hs,ht] at apart sProb tProb
  · exact inner_eq_zero_symm.mp (separated (read i) _ _ ((spectral (send t)).unit b)
      (one_mode _ _ tProb b hb) (zero_mode _ _ sProb a ha))
  · exact separated (read i) _ _ ((spectral (send s)).unit a)
      (one_mode _ _ sProb a ha) (zero_mode _ _ tProb b hb)

/-- The dimensions of the occupied supports add, including for genuinely
mixed messages with several occupied eigenmodes. -/
theorem rank_sum {send : Signs k→Density J} {read : Fin k→Effect J} (ok : Exact send read) :
    (∑s,(send s).op.rank)≤Fintype.card J := by
  classical
  let Active (s : Signs k) := {a : J // (send s).positive.1.eigenvalues a≠0}
  let modes : ((s : Signs k) × Active s) → Memory J := fun m=>(spectral (send m.1)).ket m.2.val
  have ortho : Orthonormal ℂ modes := by
    refine ⟨fun m=>(spectral (send m.1)).unit _,?_⟩
    rintro ⟨s,a⟩ ⟨t,b⟩ distinct
    by_cases eq:s=t
    · subst t
      exact (send s).positive.1.eigenvectorBasis.orthonormal.2
        (show a.val≠b.val from fun h=>distinct (by rw [Subtype.ext h]))
    · exact support_orthogonal ok eq a.val b.val
        (lt_of_le_of_ne ((spectral (send s)).nonneg _) a.property.symm)
        (lt_of_le_of_ne ((spectral (send t)).nonneg _) b.property.symm)
  have count:=ortho.linearIndependent.fintype_card_le_finrank
  change Fintype.card ((s : Signs k) × {a : J // (send s).positive.1.eigenvalues a≠0})≤_ at count
  simpa only [Fintype.card_sigma,finrank_euclideanSpace,←Matrix.IsHermitian.rank_eq_card_non_zero_eigs] using count

theorem mixed_lower {send : Signs k→Density J} {read : Fin k→Effect J} (ok : Exact send read) :
    2^k≤Fintype.card J := by
  have low:=Finset.sum_le_sum (s:=Finset.univ) (fun s _=>QuantumSearchMixedAdvice.rank_positive (send s))
  simpa [Signs] using low.trans (rank_sum ok)

theorem pure_at_saturation {send : Signs k→Density J} {read : Fin k→Effect J} (ok : Exact send read)
    (full : Fintype.card J=2^k) (s : Signs k) : (send s).op.rank=1 := by
  have low (v : Signs k) (_ : v∈Finset.univ) := QuantumSearchMixedAdvice.rank_positive (send v)
  have cap : (∑_ : Signs k,(1:ℕ))=Fintype.card J := by simp [Signs,full]
  have sumEq := le_antisymm (Finset.sum_le_sum low) ((rank_sum ok).trans_eq cap.symm)
  exact ((Finset.sum_eq_sum_iff_of_le low).mp sumEq s (Finset.mem_univ _)).symm

/-- A basis state per sign vector attains all `k` individual readouts. Each
query uses the diagonal projector onto basis labels with that bit set. -/
theorem basis_exact (k : ℕ) : Exact (k:=k) (J:=Signs k) (fun s : Signs k=>basisState s)
    (fun i : Fin k=>detector (fun s : Signs k=>s i)) := by
  intro s i
  exact basis_read (J:=Signs k) (fun t : Signs k=>t i) s

/-- Any register containing enough orthogonal labels can host the same
encoding, including the singleton encoding for the empty sign vector. -/
theorem mixed_iff (k : ℕ) : (∃(send : Signs k→Density J) (read : Fin k→Effect J),Exact send read) ↔
    2^k≤Fintype.card J := by
  classical
  constructor
  · rintro ⟨send,read,ok⟩;exact mixed_lower ok
  · intro room
    obtain ⟨embed⟩:=Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Signs k)≤Fintype.card J by simpa [Signs] using room)
    let bit (i : Fin k) (j : J) := decide (∃s : Signs k,embed s=j ∧ s i=true)
    refine ⟨fun s=>basisState (embed s),fun i=>detector (bit i),fun s i=>?_⟩
    rw [basis_read]
    simp [bit,embed.injective.eq_iff]

theorem qubits_iff (k q : ℕ) :
    (∃(send : Signs k→Density (Fin q→Bool)) (read : Fin k→Effect (Fin q→Bool)),Exact send read) ↔ k≤q := by
  rw [mixed_iff]
  simp [Nat.pow_le_pow_iff_right (by decide : 1<2)]

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.QuantumIndex
