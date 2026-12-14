import Std

/-! Recover a simple polar from its cross entries in the absence of a
    block containing a line. The input certificate is one nonzero minor
    outside each block. The variables may include radical coordinates. -/
namespace KeepingLocalWedgeEntries
variable {ι β : Type}

def det (u v : Bool × Bool) : Bool :=
  (u.1 && v.2) ^^ (u.2 && v.1)

def wedge (f : ι → Bool × Bool) (i j : ι) : Bool := det (f i) (f j)

theorem minor (a b u v : Bool × Bool) :
    (det a b && det u v) = ((det a u && det b v) ^^ (det a v && det b u)) := by
  rcases a with ⟨_|_, _|_⟩ <;> rcases b with ⟨_|_, _|_⟩ <;>
    rcases u with ⟨_|_, _|_⟩ <;> rcases v with ⟨_|_, _|_⟩ <;> rfl

def Outside (block : ι → β) (f : ι → Bool × Bool) :=
  ∀ b, ∃ u v, block u ≠ b ∧ block v ≠ b ∧ wedge f u v = true

def SameCross (block : ι → β) (f g : ι → Bool × Bool) :=
  ∀ i j, block i ≠ block j → wedge f i j = wedge g i j

variable [DecidableEq β]

theorem keep {block : ι → β} {f g : ι → Bool × Bool}
    (outside : Outside block f) (agree : SameCross block f g)
    (i j : ι) (hit : wedge f i j = true) : wedge g i j = true := by
  by_cases e : block i = block j
  · obtain ⟨u,v,hu,hv,huv⟩ := outside (block i)
    have law (p : ι → Bool × Bool) :
        (wedge p i j && wedge p u v) =
        ((wedge p i u && wedge p j v) ^^ (wedge p i v && wedge p j u)) :=
      minor _ _ _ _
    have h := law f
    rw [hit,huv,agree i u (Ne.symm hu),agree i v (Ne.symm hv),
      agree j u (by rw [← e]; exact Ne.symm hu),
      agree j v (by rw [← e]; exact Ne.symm hv),← law g] at h
    cases a : wedge g i j with
    | false => rw [a] at h; contradiction
    | true => rfl
  · exact (agree i j e).symm.trans hit

theorem unique {block : ι → β} {f g : ι → Bool × Bool}
    (outside : Outside block f) (agree : SameCross block f g) :
    ∀ i j, wedge f i j = wedge g i j := by
  have other : Outside block g := by
    intro b
    obtain ⟨u,v,hu,hv,h⟩ := outside b
    exact ⟨u,v,hu,hv,keep outside agree u v h⟩
  have rev : SameCross block g f := fun i j h => (agree i j h).symm
  intro i j
  have a := keep outside agree i j
  have b := keep other rev i j
  cases f' : wedge f i j with
  | true => exact (a f').symm
  | false =>
    cases g' : wedge g i j with
    | false => rfl
    | true =>
      have h := b g'
      rw [f'] at h
      contradiction

#print axioms minor
#print axioms keep
#print axioms unique
end KeepingLocalWedgeEntries
