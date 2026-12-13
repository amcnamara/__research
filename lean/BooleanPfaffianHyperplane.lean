/- The four entries are input directions, independent of the row basis. -/
namespace BooleanPfaffian

def pf (p q r s t u : Bool) : Bool := (p && u) ^^ (q && t) ^^ (r && s)

def minor (p q x y : Bool) : Bool := (p && y) ^^ (q && x)

set_option maxRecDepth 4096 in
theorem decomposable : ∀ a b c d e f g h : Bool,
    pf (minor a b c d) (minor a b e f) (minor a b g h)
       (minor c d e f) (minor c d g h) (minor e f g h) = false := by
  decide

theorem scaled (p q r s t u : Bool) (rank : pf p q r s t u = true)
    (z : Bool) :
    pf (z && p) (z && q) (z && r) (z && s) (z && t) (z && u) = z := by
  cases z
  · rfl
  · exact rank

variable {V : Type} (B : V → V → Bool)

def four (a b c d : V) : Bool :=
  pf (B a b) (B a c) (B a d) (B b c) (B b d) (B c d)

private theorem distribute : ∀ p q r p' q' r' s t u : Bool,
    pf (p ^^ p') (q ^^ q') (r ^^ r') s t u =
    (pf p q r s t u ^^ pf p' q' r' s t u) := by
  decide

theorem additive (add : V → V → V)
    (lin : ∀ x y z, B (add x y) z = (B x z ^^ B y z))
    (a a' b c d : V) :
    four B (add a a') b c d = (four B a b c d ^^ four B a' b c d) := by
  unfold four
  rw [lin,lin,lin]
  exact distribute _ _ _ _ _ _ _ _ _

private theorem permute : ∀ p q r s t u : Bool,
    pf p q r s t u = pf p s t q r u ∧
    pf p q r s t u = pf q p r s u t ∧
    pf p q r s t u = pf p r q t s u := by
  decide

theorem adjacent (symm : ∀ x y, B x y = B y x) (a b c d : V) :
    four B a b c d = four B b a c d ∧
    four B a b c d = four B a c b d ∧
    four B a b c d = four B a b d c := by
  unfold four
  rw [symm b a, symm c b, symm d c]
  exact permute _ _ _ _ _ _

theorem repeated (alt : ∀ x, B x x = false) (a c d : V) :
    four B a a c d = false := by
  unfold four
  rw [alt]
  cases B a c <;> cases B a d <;> rfl

#print axioms decomposable
#print axioms scaled
#print axioms additive
#print axioms adjacent
#print axioms repeated

end BooleanPfaffian
