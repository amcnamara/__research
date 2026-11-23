import PhysicalPnp.IsingListPatch

/-! Relative to a supplied spin assignment, each satisfied bond has cut
weight +1 and each broken bond has weight −1. A simultaneous flip changes
the physical energy by exactly the weight of the cut it crosses. -/

namespace PhysicalPnp.SignedCut

structure Network (V E : Type*) where
  left : E → V
  right : E → V
  negative : E → Bool

def cost (G : Network V E) (x : V → Bool) (e : E) :=
  IsingSignedPatch.edgeCost (G.negative e) (x (G.left e)) (x (G.right e))

def energy [Fintype E] (G : Network V E) (x : V → Bool) := ∑ e,cost G x e

def flip (x S : V → Bool) (i : V) := x i ^^ S i

def crosses (G : Network V E) (S : V → Bool) (e : E) := S (G.left e) ^^ S (G.right e)

def polarity (G : Network V E) (x : V → Bool) (e : E) : ℤ :=
  if cost G x e=0 then 1 else -1

def weight [Fintype E] (G : Network V E) (x S : V → Bool) : ℤ :=
  ∑ e, if crosses G S e then polarity G x e else 0

theorem flip_between (x y : V→Bool) : flip x (flip x y)=y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [flip,hx,hy]

theorem edge_delta (G : Network V E) (x S : V → Bool) (e : E) :
    (if crosses G S e then polarity G x e else 0)=(cost G (flip x S) e:ℤ)-(cost G x e:ℤ) := by
  unfold crosses polarity cost flip
  generalize G.negative e=k
  generalize x (G.left e)=a
  generalize x (G.right e)=b
  generalize S (G.left e)=u
  generalize S (G.right e)=v
  cases k <;> cases a <;> cases b <;> cases u <;> cases v <;> rfl

theorem weight_eq [Fintype E] (G : Network V E) (x S : V→Bool) :
    weight G x S=(energy G (flip x S):ℤ)-(energy G x:ℤ) := by
  simp only [weight,edge_delta,Finset.sum_sub_distrib,energy,Nat.cast_sum]

theorem improves_iff [Fintype E] (G : Network V E) (x : V→Bool) :
    (∃ S, weight G x S<0) ↔ ∃ y,energy G y<energy G x := by
  constructor
  · rintro ⟨S,h⟩
    rw [weight_eq] at h
    exact ⟨flip x S,by omega⟩
  · rintro ⟨y,h⟩
    exact ⟨flip x y,by rw [weight_eq,flip_between]; omega⟩

theorem optimal_iff [Fintype E] (G : Network V E) (x : V→Bool) :
    (∀ S,0≤weight G x S) ↔ ∀ y,energy G x≤energy G y := by
  constructor
  · intro h y
    have bound := h (flip x y)
    rw [weight_eq,flip_between] at bound
    omega
  · intro h S
    rw [weight_eq]
    have bound := h (flip x S)
    omega

theorem complement_weight [Fintype E] (G : Network V E) (x S : V→Bool) :
    weight G x (fun i => !S i)=weight G x S := by
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;> simp [crosses,a,b]

def ofListSource (F : IsingListPatch.Source n m) : Network (Fin n) (Fin m) :=
  ⟨F.left,F.right,F.negative⟩

theorem ofListSource_energy (F : IsingListPatch.Source n m) (s : Fin n→Bool) :
    energy (ofListSource F) s=IsingListPatch.sourceEnergy F s := rfl

def ofPatch (neg : IsingPatchNetwork.Cable N→Bool) :
    Network (IsingPatchLayout.Spin N) (IsingPatchLayout.Bond N) :=
  ⟨fun e => (IsingPatchLayout.ends e).1,fun e => (IsingPatchLayout.ends e).2,IsingSignedPatch.negative neg⟩

theorem ofPatch_energy (neg : IsingPatchNetwork.Cable N→Bool) (s : IsingPatchLayout.State N) :
    energy (ofPatch neg) s=IsingSignedPatch.physicalEnergy neg s := rfl

end PhysicalPnp.SignedCut
