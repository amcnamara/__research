import BooleanPfaffianHyperplane

/-! Polynomial identities for the five-site split, contraction of equal tips,
and substitution of one-hot colors. The proof degree is counted separately. -/

namespace ColoringPfaffianCoefficients
open BooleanPfaffian

theorem five : ∀ z b d : Bool,
    ((z && (z ^^ (b && d))) ^^ (b && (z && d))) = z := by
  decide

theorem clearPartner : ∀ z b d : Bool,
    ((z ^^ (b && d)) ^^ (b && (z ^^ (b && d)))) = (z && (!b)) := by
  decide

theorem contract : ∀ z b i j : Bool,
    ((z && ((z && j) ^^ (b && i))) ^^ (i && (z && (!b)))) =
      (z && (i ^^ j)) := by
  decide

theorem distinct : ∀ a b c d : Bool,
    minor a b c d = ((a || b) && (c || d) && ((a ^^ c) || (b ^^ d))) := by
  decide

structure Label where
  x : Bool
  y : Bool
  z : Bool

def u (a : Label) := a.x ^^ a.z
def v (a : Label) := a.y ^^ a.z
def parity (a : Label) := a.x ^^ a.y ^^ a.z
def diagonal (a b : Label) :=
  (a.x && b.x) ^^ (a.y && b.y) ^^ (a.z && b.z)

theorem expand (a b : Label) :
    minor (u a) (v a) (u b) (v b) =
    ((parity a && parity b) ^^ diagonal a b) := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨r,s,t⟩
  revert x y z r s t
  decide

theorem edge (a b : Label) (ha : parity a = true) (hb : parity b = true)
    (hd : diagonal a b = false) : minor (u a) (v a) (u b) (v b) = true := by
  rw [expand,ha,hb,hd]
  rfl

def entry (h : Bool) (a b : Label) :=
  if h then true else minor (u a) (v a) (u b) (v b)

def sound (h : Bool) (a b : Label) :=
  h = true → parity a = true ∧ parity b = true ∧ diagonal a b = false

theorem replace (h : Bool) (a b : Label) (ok : sound h a b) :
    entry h a b = minor (u a) (v a) (u b) (v b) := by
  cases h
  · rfl
  · obtain ⟨p,q,r⟩ := ok rfl
    exact (edge a b p q r).symm

theorem localSubstitution (a b c d : Label) (ij ik il jk jl kl : Bool)
    (ab : sound ij a b) (ac : sound ik a c) (ad : sound il a d)
    (bc : sound jk b c) (bd : sound jl b d) (cd : sound kl c d) :
    pf (entry ij a b) (entry ik a c) (entry il a d) (entry jk b c)
      (entry jl b d) (entry kl c d) = false := by
  rw [replace _ _ _ ab, replace _ _ _ ac, replace _ _ _ ad,
      replace _ _ _ bc, replace _ _ _ bd, replace _ _ _ cd]
  exact decomposable _ _ _ _ _ _ _ _

#print axioms five
#print axioms clearPartner
#print axioms contract
#print axioms distinct
#print axioms expand
#print axioms edge
#print axioms replace
#print axioms localSubstitution

end ColoringPfaffianCoefficients
