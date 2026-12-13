import ShortParityBoundary

/-! Two short representatives may be chosen independently. -/
namespace PairedReachedSyndromes
open ShortParity
variable {n m : Nat}
def headBit (b : Bool) (u : Mask n) : Mask (n+1) := Fin.cases b u

theorem weighed (b : Bool) (u : Mask n) :
    weight (headBit b u) = (if b then 1 else 0)+weight u := by
  have x : tailMask (headBit b u) = u := by funext i; simp [tailMask,headBit]
  rw [weight,x]
  simp [headBit]

theorem consXor (a b : Bool) (x y : Mask n) :
    sx (headBit a x) (headBit b y) = headBit (a ^^ b) (sx x y) := by
  funext i
  cases i using Fin.cases
  · simp [sx,headBit]
  · simp [sx,headBit]

theorem spread (z : Mask n) :
    ∃ x y, sx x y = z ∧ weight x + weight y = weight z ∧
      weight x ≤ weight y+1 ∧ weight y ≤ weight x+1 := by
  induction n with
  | zero =>
    have a : z = emptyMask := by funext i; exact Fin.elim0 i
    exact ⟨z,z,by simp [a]⟩
  | succ n ih =>
    obtain ⟨x,y,old,hx,a,b⟩ := ih (tailMask z)
    have hk : headBit (z 0) (tailMask z) = z := by
      funext i
      cases i using Fin.cases <;> simp [headBit,tailMask]
    have hz := weighed (z 0) (tailMask z)
    rw [hk] at hz
    rcases (inferInstance : Decidable (weight x ≤ weight y)) with bound | bound
    · refine ⟨headBit false x, headBit (z 0) y, ?_, ?_⟩
      · rw [consXor,old,Bool.false_xor,hk]
      simp only [weighed, Bool.false_eq_true, if_false]
      cases hc : z 0 <;> simp [hc] at hz ⊢ <;> omega
    · refine ⟨headBit (z 0) x, headBit false y, ?_, ?_⟩
      · rw [consXor,old,Bool.xor_false,hk]
      simp only [weighed, Bool.false_eq_true, if_false]
      cases hc : z 0 <;> simp [hc] at hz ⊢ <;> omega

def reached (M : Mask n → Mask m) (t : Nat) (s : Mask m) :=
  ∃ a, weight a ≤ t ∧ M a = s

variable (M : Mask n → Mask m) (linear : ∀ x y, M (sx x y) = sx (M x) (M y))
include linear

theorem paired (s shift : Mask m) (t : Nat) :
    (reached M t s ∧ reached M t (sx s shift)) ↔
      ∃ z, M z = shift ∧ ∃ x, M x = s ∧ weight x ≤ t ∧ weight (sx x z) ≤ t := by
  constructor
  · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    refine ⟨sx x y,?_,x,ex,hx,?_⟩
    · rw [linear,ex,ey,← sx_assoc,sx_self,empty_sx]
    rw [← sx_assoc,sx_self,empty_sx]
    exact hy
  · rintro ⟨z,hz,x,ex,hx,hy⟩
    exact ⟨⟨x,hx,ex⟩,sx x z,hy,by rw [linear,hz,ex]⟩

theorem nonempty (shift : Mask m) (t : Nat) :
    (∃ s, reached M t s ∧ reached M t (sx s shift)) ↔ reached M (2*t) shift := by
  constructor
  · rintro ⟨s,r⟩
    obtain ⟨z,hz,x,_,a,b⟩ := (paired M linear s shift t).mp r
    have bound := weight_sx x (sx x z)
    rw [← sx_assoc,sx_self,empty_sx] at bound
    exact ⟨z,by omega,hz⟩
  · rintro ⟨z,h,hz⟩
    obtain ⟨x,y,v,sum,lo,hi⟩ := spread z
    rw [← v, linear] at hz
    exact ⟨M x,⟨x,by omega,rfl⟩,y,by omega,by rw [← hz,← sx_assoc,sx_self,empty_sx]⟩

omit linear in
theorem oneSite (t a b : Nat) :
    (if a ≤ t ∧ b+1 ≤ t then 1 else 0) + (if a+1 ≤ t ∧ b ≤ t then 1 else 0)
    ≤ (if a ≤ t ∧ b ≤ t then 1 else 0) + (if a+1 ≤ t ∧ b+1 ≤ t then 1 else 0) := by
  rcases Nat.lt_trichotomy a t with x | x | x
  · have y : a ≤ t := Nat.le_of_lt x
    have z : a+1 ≤ t := x
    simp only [y,z,true_and]
    exact Nat.le_of_eq (Nat.add_comm _ _)
  · subst a
    have no : ¬ t+1 ≤ t := Nat.not_succ_le_self t
    rcases (inferInstance : Decidable (b ≤ t)) with y | y
    · have z : ¬ b+1 ≤ t := by omega
      simp [z,y,no]
    rcases (inferInstance : Decidable (b+1 ≤ t)) with z | z <;> simp [y,z,no]
  have y : ¬ a ≤ t := by omega
  have z : ¬ a+1 ≤ t := by omega
  simp [y,z]

#print axioms spread
#print axioms paired
#print axioms nonempty
#print axioms oneSite
end PairedReachedSyndromes
