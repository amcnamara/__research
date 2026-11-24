import PhysicalPnp.TourSwitchLaneQuantum

/-! Exact one-way communication for a Boolean function with finitely many
distinct rows. The receiver knows the entire column and can choose any
binary effect on the complex register. The sender may prepare a mixed state.
The communicated register is the only quantum system shared between them. -/
namespace PhysicalPnp.TourSwitchExactRows

open FixedSearchFingerprint (Effect mixedProbability)
open QuantumSearchRegister (Memory)
open QuantumSearchMixedAdvice (Density spectral)
open TourSwitchLaneQuantum (basisState detector)
open scoped InnerProductSpace
open private one_mode zero_mode from PhysicalPnp.TourSwitchLaneQuantum

variable {A B S : Type*} {f : A → B → Bool}

/-- Every distinct response row has a label and every label occurs. -/
structure Table (f : A → B → Bool) (S : Type*) where
  name : A → S
  answer : S → B → Bool
  onto : Function.Surjective name
  correct : ∀ a b, answer (name a) b=f a b
  separate : ∀ i j : S, i≠j → ∃ b, answer i b≠answer j b

def ClassicalExact (f : A → B → Bool) (Γ : Type*) : Prop :=
  ∃ (send : A → Γ) (read : Γ → B → Bool), ∀ a b, read (send a) b=f a b

def MixedExact (f : A → B → Bool) (H : Type*) [Fintype H] [DecidableEq H] : Prop :=
  ∃ (send : A → Density H) (read : B → Effect H), ∀ a b,
    mixedProbability (read b) (send a) = if f a b then 1 else 0

noncomputable section

/-- The labels identify precisely the actually attainable response functions. -/
def Table.rows (T : Table f S) : S ≃ Set.range f :=
  Equiv.ofBijective (fun s => ⟨T.answer s,by
    obtain ⟨a,rfl⟩ := T.onto s
    exact ⟨a,funext fun b => (T.correct a b).symm⟩⟩) (by
      constructor
      · intro i j eq
        by_contra ne
        obtain ⟨b,different⟩ := T.separate i j ne
        exact different (congrArg (fun z : Set.range f => z.val b) eq)
      · rintro ⟨row,a,rfl⟩
        exact ⟨T.name a,Subtype.ext (funext (T.correct a))⟩)

theorem classical_iff (T : Table f S) [Fintype S] (Γ : Type*) [Fintype Γ] :
    ClassicalExact f Γ ↔ Fintype.card S≤Fintype.card Γ := by
  classical
  constructor
  · rintro ⟨send,read,exact_⟩
    let pick := Function.surjInv T.onto
    have back : Function.RightInverse pick T.name := Function.rightInverse_surjInv T.onto
    apply Fintype.card_le_of_injective (send ∘ pick)
    intro i j same
    by_contra ne
    obtain ⟨b,different⟩ := T.separate i j ne
    apply different
    calc T.answer i b = f (pick i) b := by rw [←T.correct,back]
         _ = f (pick j) b := (exact_ _ _).symm.trans ((congrArg (fun z => read z b) same).trans (exact_ _ _))
         _ = T.answer j b := by rw [←T.correct,back]
  · intro room
    obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le room
    refine ⟨embed ∘ T.name,fun g b => decide (∃ s : S, embed s=g ∧ T.answer s b=true),?_⟩
    intro a b
    simp [embed.injective.eq_iff,T.correct]

/-- Any occupied spectral modes of states giving different exact answers to
one effect are orthogonal, in either orientation of the two answers. -/
theorem distinct_modes {H : Type*} [Fintype H] [DecidableEq H] (E : Effect H)
    (ρ σ : Density H) (x y : Bool) (different : x≠y)
    (hx : mixedProbability E ρ=if x then 1 else 0)
    (hy : mixedProbability E σ=if y then 1 else 0)
    (i j : H) (hi : 0<(spectral ρ).weight i) (hj : 0<(spectral σ).weight j) :
    ⟪(spectral ρ).ket i,(spectral σ).ket j⟫_ℂ=0 := by
  cases x <;> cases y
  · exact (different rfl).elim
  · exact inner_eq_zero_symm.mpr (TourSwitchLaneQuantum.separated E _ _ ((spectral σ).unit _)
      (one_mode E σ hy j hj) (zero_mode E ρ hx i hi))
  · exact TourSwitchLaneQuantum.separated E _ _ ((spectral ρ).unit _)
      (one_mode E ρ hx i hi) (zero_mode E σ hy j hj)
  · exact (different rfl).elim

theorem mixed_iff (T : Table f S) [Fintype S] (H : Type*) [Fintype H] [DecidableEq H] :
    MixedExact f H ↔ Fintype.card S≤Fintype.card H := by
  classical
  constructor
  · rintro ⟨send,read,exact_⟩
    let pick := Function.surjInv T.onto
    have back : Function.RightInverse pick T.name := Function.rightInverse_surjInv T.onto
    let ρ (s : S) := send (pick s)
    have live (s : S) : ∃ j, 0<(spectral (ρ s)).weight j := by
      obtain ⟨j,positive,_⟩ := QuantumSearchMixedAdvice.supported (spectral (ρ s)) (fun _ => 0)
      exact ⟨j,positive⟩
    choose mode positive using live
    let v (s : S) : Memory H := (spectral (ρ s)).ket (mode s)
    have outcome (s : S) (b) : mixedProbability (read b) (ρ s)=if T.answer s b then 1 else 0 := by
      change mixedProbability (read b) (send (pick s))=_
      rw [exact_,←T.correct,back]
    have orthogonal : Orthonormal ℂ v := by
      refine ⟨fun s => (spectral (ρ s)).unit _,?_⟩
      intro i j ne
      obtain ⟨b,different⟩ := T.separate i j ne
      exact distinct_modes (read b) (ρ i) (ρ j) _ _ different (outcome i b) (outcome j b) _ _
        (positive i) (positive j)
    simpa only [finrank_euclideanSpace] using orthogonal.linearIndependent.fintype_card_le_finrank
  · intro room
    obtain ⟨send,read,good⟩ := (classical_iff T H).mpr room
    refine ⟨basisState ∘ send,fun b => detector (fun i => read i b),?_⟩
    intro a b
    simp only [Function.comp_apply,TourSwitchLaneQuantum.basis_read,good]

end
end PhysicalPnp.TourSwitchExactRows
