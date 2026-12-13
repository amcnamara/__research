import Std

namespace HiddenLinkOrientation

private theorem cross (a b x y : Bool)
    (h : (a ^^ x) = (b ^^ y)) : (x ^^ y) = (a ^^ b) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all

theorem uniqueReversal {R I : Type} (live : R → I → Prop) (root : R)
    (overlap : ∀ r, ∃ i, live r i ∧ live root i) (cover : ∀ i, ∃ r, live r i)
    (a b : R → Bool) (u v : I → Bool)
    (heq : ∀ r i, live r i → (a r ^^ u i) = (b r ^^ v i)) :
    ∀ i, (u i ^^ v i) = (a root ^^ b root) := by
  intro i
  obtain ⟨r,hr⟩ := cover i
  obtain ⟨j,hj,hroot⟩ := overlap r
  exact (cross _ _ _ _ (heq r i hr)).trans
    ((cross _ _ _ _ (heq r j hj)).symm.trans (cross _ _ _ _ (heq root j hroot)))

theorem oppositeExcluded (n h : Nat) (hn : n % 30 = 13)
    (hl : h ≤ n) (hh : h % 30 = 0) : (n-h) % 30 = 13 := by
  omega

theorem signedResidue (old physical reversed hit : Nat)
    (weighted : physical + 2*hit = old + 30*reversed)
    (whole : hit % 15 = 0) :
    physical % 15 = old % 15 := by
  omega

end HiddenLinkOrientation
