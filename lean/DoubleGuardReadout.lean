import BinaryPinSubstitution

/- Degree in the Boolean quotient. The ordinary polynomial-calculus version
   also pays for reducing squares, as explained in the accompanying note. -/
namespace DoubleGuardReadout
open BinaryPinSubstitution

variable {I : Type} {A : Poly I → Prop}
variable {r t D : Nat} {p q : Poly I}

def prod (p q : Poly I) : Poly I := fun z => p z && q z

theorem weaken (lp : Low r p) (h : r ≤ D) : Low D p := by
  induction h with
  | refl => exact lp
  | step _ ih => exact .up ih

theorem bound (lp : Low r p) (lq : Low t q) : Low (r+t) (prod q p) := by
  induction lq with
  | const d b =>
    cases b
    · exact .const _ _
    · exact weaken lp (Nat.le_add_right _ _)
  | up _ ih => exact .up ih
  | step i _ ih =>
    rw [show ∀ q : Poly I, prod (mul i q) p = mul i (prod q p) by
      intro q; funext z; exact Bool.and_assoc _ _ _]
    exact .step i ih
  | sum _ _ ih ik =>
    rw [show ∀ q s : Poly I, prod (add q s) p = add (prod q p) (prod s p) by
      intro q s; funext z; dsimp only [prod, add]
      cases p z <;> cases q z <;> cases s z <;> rfl]
    exact .sum ih ik

/-- The previous proof may already use the entire allowed degree D. -/
theorem multiply (hp : PC A D p) (lp : Low r p) (lq : Low t q)
    (h : r+t ≤ D) : PC A D (prod q p) := by
  induction lq with
  | const _ b => cases b; exact .zero; exact hp
  | up _ ih => exact ih (Nat.le_trans (Nat.le_succ _) h)
  | step i hq ih =>
    rw [show ∀ q : Poly I, prod (mul i q) p = mul i (prod q p) by
      intro q; funext z; exact Bool.and_assoc _ _ _]
    exact .step i (ih (Nat.le_trans (Nat.le_succ _) h))
      (weaken (.step i (bound lp hq)) h)
  | sum _ _ ih ik =>
    rw [show ∀ q s : Poly I, prod (add q s) p = add (prod q p) (prod s p) by
      intro q s; funext z; dsimp only [prod, add]
      cases p z <;> cases q z <;> cases s z <;> rfl]
    exact .sum (ih h) (ik h)

def guard (i : I) (a : Poly I) := mul i (add (con true) a)

theorem lift (i : I) {a b : Poly I} (la : Low 1 a) (lb : Low 1 b)
    (lq : Low t q) (h : t+3 ≤ D)
    (ha : PC A D (guard i a)) (hb : PC A D (guard i b))
    (suffix : PC A D (prod b (prod a q))) : PC A D (mul i q) := by
  have h₂ : 2+t ≤ D := by omega
  have h₃ : 3+t ≤ D := by omega
  have g : Low 2 (guard i b) := .step i (.sum (.const _ _) lb)
  have left := multiply ha (show Low 2 (guard i a) from
    .step i (.sum (.const _ _) la)) lq h₂
  have right := multiply (multiply hb g la (by omega)) (bound g la) lq h₃
  have last := PC.step i suffix (weaken (.step i (bound (bound lq la) lb)) h)
  have e : add (add (prod q (guard i a)) (prod q (prod a (guard i b))))
      (mul i (prod b (prod a q))) = mul i q := by
    funext z
    dsimp only [prod, guard, add, mul, con]
    cases z i <;> cases q z <;> cases a z <;> cases b z <;> rfl
  rw [← e]
  exact .sum (.sum left right) last

#print axioms bound
#print axioms multiply
#print axioms lift
end DoubleGuardReadout
