import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
For a bit changing from b to its opposite, a gated product has a
known old value once the old masks are given. A unary change of that
value identifies the new protected bit. Count the advice needed to
cover all pairs of independent strings by such repairs.
-/
namespace UnaryRepair
variable {V I J R A X : Type}
abbrev Word (V : Type) := V → Bool

/-- Coordinates and the required identities on actual satisfying words.
I includes primary and mask positions. J can be a much smaller subset.
The product is only read for two different positions. -/
structure Layer (V I J R : Type) where
  primary : I → V
  protectedBit : J → V
  position : I → J → Bool → V
  offset : I → J → Bool → R → Bool
  masks : Word V → R
  valid : Word V → Prop
  correct : ∀ w, valid w → ∀ i j, primary i ≠ protectedBit j → ∀ b : Bool,
    w (position i j b) =
      (((w (primary i) ^^ b) && w (protectedBit j)) ^^ offset i j b (masks w))

theorem majorityBit : ∀ u v b r : Bool,
    let p := (u ^^ b ^^ r)
    let q := (v ^^ r)
    ((p && q) || (p && r) || (q && r)) = (((u ^^ b) && v) ^^ r) := by decide

variable [DecidableEq V]
def predict (L : Layer V I J R) (act : V → Bool → Bool)
    (i : I) (b : Bool) (r s : R) (j : J) : Bool :=
  if L.primary i = L.protectedBit j then !b else
    act (L.position i j b) (L.offset i j b r) ^^ L.offset i j b s

/-- Neither the input solution nor its repair occurs on the right.
The old trigger bit and two mask values are guesses. -/
theorem reconstruct (L : Layer V I J R) (act : V → Bool → Bool)
    {x y : Word V} (hx : L.valid x) (hy : L.valid y)
    {i : I} (change : y (L.primary i) ≠ x (L.primary i))
    (action : ∀ j, L.primary i ≠ L.protectedBit j →
      let v := L.position i j (x (L.primary i))
      y v = act v (x v)) :
    ∀ j, y (L.protectedBit j) =
      predict L act i (x (L.primary i)) (L.masks x) (L.masks y) j := by
  intro j
  unfold predict
  split
  next eq =>
    rw [← eq]
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ change
  next ne =>
    have old := L.correct x hx i j ne (x (L.primary i))
    have new := L.correct y hy i j ne (x (L.primary i))
    have flip : (y (L.primary i) ^^ x (L.primary i)) = true :=
      (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ change
    simp only [Bool.xor_self, Bool.false_and, Bool.false_xor] at old
    rw [flip,Bool.true_and] at new
    have e := action j ne
    dsimp only at e
    rw [old,new] at e
    exact (show ∀ a b c : Bool, (a ^^ b) = c → a = (c ^^ b) by decide) _ _ _ e

/-- The tag A includes the choice of rule, plus any guessed exceptional
outputs at product or mask sites and old unrecoverable protected bits.
Only the affected side needs to be decoded. -/
structure Record (V J R A : Type) where
  act : Bool → A → V → Bool → Bool
  undo : Bool → A → J → Bool → Bool
  mask : Bool → A → R

variable (L : Layer V I J R) (T : Record V J R A)
    (old : (Bool → X) → Bool → Word V)

def recorded (p : Bool → X) (d : Bool) (a : A) (i : I) : Prop :=
  ∃ y : Word V, L.valid y ∧ y (L.primary i) ≠ old p d (L.primary i) ∧
    L.masks y = T.mask d a ∧
    (∀ j, L.primary i ≠ L.protectedBit j →
      let v := L.position i j (old p d (L.primary i))
      y v = T.act d a v (old p d v)) ∧
    (∀ j, T.undo d a j (y (L.protectedBit j)) = old p d (L.protectedBit j))

/-- If the chosen side was changed, a tag and a trigger identify
its whole input string, given the one old trigger bit. -/
theorem determined
    (live : ∀ p d, L.valid (old p d))
    (fixed : ∀ p q d, L.masks (old p d) = L.masks (old q d))
    (reads : ∀ p q d, (∀ j, old p d (L.protectedBit j) = old q d (L.protectedBit j)) →
       p d = q d)
    {p q : Bool → X} {d : Bool} {a : A} {i : I}
    (hp : recorded L T old p d a i) (hq : recorded L T old q d a i)
    (same : old p d (L.primary i) = old q d (L.primary i)) :
    p d = q d := by
  obtain ⟨y,hy,cy,my,fy,uy⟩ := hp
  obtain ⟨z,hz,cz,mz,fz,uz⟩ := hq
  apply reads
  intro j
  rw [← uy j,← uz j, reconstruct L _ (live p d) hy cy fy j,
    reconstruct L _ (live q d) hz cz fz j,same,my,mz,fixed p q d]

theorem price [Fintype I] [Fintype A] [Fintype X] [Nonempty X]
    (live : ∀ p d, L.valid (old p d))
    (fixed : ∀ p q d, L.masks (old p d) = L.masks (old q d))
    (reads : ∀ p q d, (∀ j, old p d (L.protectedBit j) = old q d (L.protectedBit j)) →
       p d = q d)
    (covers : ∀ p, ∃ d a i, recorded L T old p d a i) :
    Fintype.card X ≤ 4 * Fintype.card A * Fintype.card I := by
  classical
  choose d a i h using covers
  let code (p : Bool → X) :=
    (d p,a p,i p,old p (d p) (L.primary (i p)),p (!(d p)))
  have inj : Function.Injective code := by
    intro p q eq
    simp only [code, Prod.mk.injEq] at eq
    obtain ⟨ed,ea,ei,eb,ew⟩ := eq
    have hp := h p
    rw [ed,ea,ei] at hp
    rw [ed,ei] at eb
    rw [ed] at ew
    have eu := determined L T old live fixed reads hp (h q) eb
    funext u
    rcases (show ∀ b c : Bool, b = c ∨ b = !c by decide) u (d q) with e|e
    · rw [e,eu]
    · rw [e,ew]
  have bound := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, pow_two] at bound
  have h1 : Fintype.card X * Fintype.card X ≤
      (4 * Fintype.card A * Fintype.card I) * Fintype.card X := by
    refine bound.trans_eq ?_
    rw [show (4 : Nat) = 2 * 2 by decide]
    ac_rfl
  exact Nat.le_of_mul_le_mul_right h1 Fintype.card_pos

#print axioms majorityBit
#print axioms reconstruct
#print axioms determined
#print axioms price
end UnaryRepair
