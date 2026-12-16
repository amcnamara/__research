import ShortParityBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bounded row certificates with one current bit and the exact
    linear sum of the corresponding two signed partition spaces. -/

namespace SignedFilters
open ShortParity
variable {r n L : Nat} {X : System r n} {p : Fin n}

/-- Nonempty short combinations never have a singleton boundary.
    The four-fifths bound allows rows with three sites. -/
structure grows (X : System r n) (L : Nat) : Prop where
  width : ∀ F, weight F ≤ 2*L → 4*weight F ≤ 5*weight (boundary X F)
  noUnit : ∀ F, weight F ≤ 2*L → weight (boundary X F) ≠ 1

def mark (p : Fin n) (b : Bool) := if b then unitMask p else emptyMask

def Label (X : System r n) (L : Nat) (p : Fin n) (S : Mask n) (F : Mask r) (b : Bool) :=
  weight F ≤ L ∧ boundary X F = sx S (mark p b)

theorem uniqueLabel (g : grows X L)
    {S F G b c} (h : Label X L p S F b) (j : Label X L p S G c) :
    F=G ∧ b=c := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨j₁,j₂⟩ := j
  have w := weight_sx F G
  have t := g.width (sx F G) (by omega)
  have u : boundary X (sx F G) = sx (mark p b) (mark p c) := by
    rw [boundary_sx,h₂,j₂,sx_comm S (mark p b),sx_join]
  have notOne := g.noUnit (sx F G) (by omega)
  rw [u] at t notOne
  have e : weight (sx (mark p b) (mark p c)) ≤ 1 := by
    cases b <;> cases c <;> simp [mark]
  have q := eq_of_sx_empty (empty_of_weight_zero (a:=sx F G) (by omega))
  subst G
  have i := congrArg weight u
  simp only [sx_self,boundary_empty,weight_empty] at i
  exact ⟨rfl,by revert i; cases b <;> cases c <;> simp [mark]⟩

theorem chain (g : grows X L) {S T F G b c}
    (h : Label X L p S F b) (j : Label X L p T G c)
    (endpoints : 5*(weight (sx S T)+1) ≤ 4*L) :
    Label X L p (sx S T) (sx F G) (b ^^ c) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨j₁,j₂⟩ := j
  have w := weight_sx F G
  have u : boundary X (sx F G) = sx (sx S T) (mark p (b ^^ c)) := by
    rw [boundary_sx,h₂,j₂]
    have alt : mark p (b ^^ c) = sx (mark p b) (mark p c) := by
      cases b <;> cases c <;> simp [mark]
    rw [alt]
    funext i
    simp only [sx]
    cases S i <;> cases T i <;> cases mark p b i <;> cases mark p c i <;> rfl
  have t := g.width (sx F G) (by omega)
  rw [u] at t
  have h' := weight_sx (sx S T) (mark p (b ^^ c))
  have e : weight (mark p (b ^^ c)) ≤ 1 := by
    cases b <;> cases c <;> simp [mark]
  exact ⟨by omega,u⟩

noncomputable section
variable {I k : Type} [Field k]
def sign (b : Bool) (x : k) := if b then -x else x

def flat (R : I → I → Prop) (w : I → k) :=
  ∀ i j, R i j → w i = w j

def part (R : I → I → Prop) (s : I → Bool) (w : I → k) :=
  flat R (fun i => sign (s i) (w i))

def split (R : I → I → Prop) (b : I → Bool) (i j : I) := R i j ∧ b i = b j

private def pick (w : I → k) (P : I → Prop) : k := by
  classical
  exact if h : ∃ j, P j then w h.choose else 0

private theorem liftPart {R : I → I → Prop} (e : Equivalence R)
    {b : I → Bool} {w : I → k} (h : flat (split R b) w) :
    ∃ f : Bool → I → k, (∀ a, flat R (f a)) ∧ ∀ i, f (b i) i = w i := by
  refine ⟨fun a i => pick w (fun j => R i j ∧ b j = a),?_,?_⟩
  · intro a i j r
    have eq : (fun z => R i z ∧ b z = a) = (fun z => R j z ∧ b z = a) := by
      funext z
      exact propext ⟨fun u => ⟨e.trans (e.symm r) u.1,u.2⟩,fun u => ⟨e.trans r u.1,u.2⟩⟩
    exact congrArg (pick w) eq
  · intro i
    have existsJ : ∃ j, R i j ∧ b j = b i := ⟨i,e.refl i,rfl⟩
    simp only [pick,dif_pos existsJ]
    exact h _ _ ⟨e.symm existsJ.choose_spec.1,existsJ.choose_spec.2⟩

/-- If the second sign system differs by a bit on each position,
    the two spaces span exactly the partition split by these bits. -/
theorem merge {R : I → I → Prop} (e : Equivalence R) (two : (2 : k) ≠ 0)
    (s b : I → Bool) (x : I → k) :
    (∃ u v, part R s u ∧ part R (fun i => s i ^^ b i) v ∧ ∀ i, x i=u i+v i)
      ↔ part (split R b) s x := by
  constructor
  · rintro ⟨u,v,hu,hv,h⟩ i j ⟨ij,hb⟩
    have l := hu i j ij
    have r := hv i j ij
    dsimp only at l r ⊢
    rw [h i,h j]
    rw [hb] at r
    cases e₁ : s i <;> cases e₂ : s j <;> cases e₃ : b j <;>
      simp [sign,e₁,e₂,e₃] at l r ⊢ <;> simp [l,r,add_comm]
    simp [← r,add_comm]
  · intro h
    obtain ⟨f,hf,l⟩ := liftPart e h
    refine ⟨fun i => sign (s i) ((f false i + f true i)/2),
      fun i => sign (s i ^^ b i) ((f false i - f true i)/2),?_,?_,?_⟩
    · intro i j adj
      simp only [hf false i j adj,hf true i j adj]
      cases s i <;> cases s j <;> simp [sign]
    · intro i j adj
      simp only [hf false i j adj,hf true i j adj]
      cases s i ^^ b i <;> cases s j ^^ b j <;> simp [sign]
    · intro i
      have a := l i
      cases e₁ : s i <;> cases e₂ : b i <;>
        simp [sign,e₁,e₂] at a ⊢ <;> rw [a] <;> field_simp <;> ring

end
end SignedFilters

#print axioms SignedFilters.uniqueLabel
#print axioms SignedFilters.chain
#print axioms SignedFilters.merge
