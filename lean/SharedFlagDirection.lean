import DoubleGuardReadout

/- Pay for the degree of the *reduced* first product when the chosen
   factor belongs to the shared directions. -/
namespace SharedFlagDirection
open BinaryPinSubstitution DoubleGuardReadout

variable {I : Type} {A : Poly I → Prop} {t D : Nat}

theorem step (i : I) {g h q : Poly I}
    (lg : Low 1 g) (lh : Low 1 h) (lq : Low t q)
    (kept : Low t (prod h q)) (budget : t+2 ≤ D)
    (gg : PC A D (guard i g)) (gh : PC A D (guard i h))
    (suffix : PC A D (prod g (prod h q))) : PC A D (mul i q) := by
  have cap : 2+t ≤ D := by omega
  have clear := multiply gh (show Low 2 (guard i h) from
    .step i (.sum (.const _ _) lh)) lq cap
  have next := multiply gg (show Low 2 (guard i g) from
    .step i (.sum (.const _ _) lg)) kept cap
  have last := PC.step i suffix (weaken (.step i (bound kept lg)) budget)
  have e : add (add (prod q (guard i h)) (prod (prod h q) (guard i g)))
      (mul i (prod g (prod h q))) = mul i q := by
    funext z
    dsimp only [prod, DoubleGuardReadout.guard, add, mul, con]
    cases z i <;> cases q z <;> cases h z <;> cases g z <;> rfl
  rw [← e]
  exact .sum (.sum clear next) last

def agree (a b : Poly I) := add (con true) (add a b)

theorem implicitDirection (i : I) {a b q : Poly I}
    (la : Low 1 a) (lb : Low 1 b) (lq : Low t q)
    (kept : Low t (prod (agree a b) q)) (budget : t+2 ≤ D)
    (ha : PC A D (guard i a)) (hb : PC A D (guard i b))
    (suffix : PC A D (prod a (prod b q))) : PC A D (mul i q) := by
  have e : guard i (agree a b) = add (guard i a) (guard i b) := by
    funext z
    dsimp only [DoubleGuardReadout.guard, agree, add, mul, con]
    cases z i <;> cases a z <;> cases b z <;> rfl
  apply step i la (show Low 1 (agree a b) from .sum (.const _ _) (.sum la lb))
    lq kept budget ha
  · rw [e]
    exact .sum ha hb
  · rw [show prod a (prod (agree a b) q) = prod a (prod b q) by
      funext z
      dsimp only [prod, agree, add, con]
      cases a z <;> cases b z <;> cases q z <;> rfl]
    exact suffix

#print axioms step
#print axioms implicitDirection
end SharedFlagDirection
