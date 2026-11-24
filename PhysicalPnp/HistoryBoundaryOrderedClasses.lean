import PhysicalPnp.HistoryBoundaryOrderedLift
import PhysicalPnp.HistoryBoundaryNative

/-! A local cell really has a finite bank of Boolean ports ordered by
inclusion. Imposing monotonicity on its bulk gate and observation leaves
ordinary P and NP intact when the original loader remains available. -/
namespace PhysicalPnp.HistoryBoundaryOrderedLift

structure BitOrder (D : LocalDevice) where
  Port : Type
  finite : Fintype Port
  encode : D.State ≃ Finset Port
  gate : ∀ {a b c x y z}, encode a ⊆ encode x → encode b ⊆ encode y → encode c ⊆ encode z →
    encode (D.tick a b c) ⊆ encode (D.tick x y z)
  read : ∀ {a b}, encode a ⊆ encode b → D.read a=true → D.read b=true

def bitOrder (D : LocalDevice) [DecidableEq D.State] : BitOrder (lift D) where
  Port := D.State
  finite := D.finiteState
  encode := Equiv.refl (Finset D.State)
  gate := ordered_step D.tick
  read := ordered_read D.read

def OrderedP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (_ : BitOrder D) (p : Polynomial ℕ), ∀ x, D.output x (p.eval x.length)=L x

def OrderedNP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (_ : BitOrder D) (s t : Polynomial ℕ), HistoryBoundaryNative.Verifies L D s t

theorem orderedP_iff (L : Language) : OrderedP L ↔ InP L := by
  rw [←inLocalP_iff_inP]
  constructor
  · rintro ⟨D,_,p,runs⟩
    exact ⟨D,p,runs⟩
  · rintro ⟨D,p,runs⟩
    classical
    refine ⟨lift D,bitOrder D,p,fun x => ?_⟩
    exact (verdict D x [] (p.eval x.length)).trans (runs x)

theorem orderedNP_iff (L : Language) : OrderedNP L ↔ InNP L := by
  constructor
  · rintro ⟨D,_,s,t,cert⟩
    exact inLocalNP_iff_inNP.mp ⟨D,s,t,cert⟩
  · intro np
    obtain ⟨D,deq,s,t,checks⟩ := realizes_np np
    letI := deq
    exact ⟨lift D,bitOrder D,s,t,checks⟩

/-- The ordinary comparison can itself be posed on finite monotone bulk
dynamics using the public raw loader and a single clock at every length. -/
theorem equality_iff : PEqualsNP ↔ ∀ L : Language, OrderedP L ↔ OrderedNP L := by
  simp only [PEqualsNP,orderedP_iff,orderedNP_iff]

end PhysicalPnp.HistoryBoundaryOrderedLift
