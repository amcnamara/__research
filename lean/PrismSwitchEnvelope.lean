import Std

namespace PrismSwitchEnvelope

-- A position v in an interval [a,b] and an extra s-valued color.
-- The new position is feasible whenever a is. There are s+1 output colors.
def encode (s : Nat) (p : Nat × Fin s) : Nat × Fin (s+1) :=
  let z := s*p.1+p.2.val
  (z/(s+1),⟨z%(s+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem below (s a b : Nat) (p : Nat × Fin s)
    (top : p.1 ≤ b) (width : s*b ≤ (s+1)*a) :
    (encode s p).1 ≤ a := by
  have cv := p.2.isLt
  have le := Nat.mul_le_mul_left s top
  change s*b ≤ s.succ*a at width
  change (s*p.1+p.2.val)/(s+1) ≤ a
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.succ_pos s),
      Nat.succ_mul a, Nat.mul_comm a]
  omega

theorem recover (s : Nat) (p q : Nat × Fin s)
    (same : encode s p = encode s q) : p=q := by
  have eq := congrArg (fun z : Nat × Fin (s+1) => (s+1)*z.1+z.2.val) same
  simp only [encode, Nat.div_add_mod] at eq
  have c := congrArg (fun z => z%s) eq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at c
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  exact Prod.ext (Nat.mul_left_cancel pos (Nat.add_right_cancel (eq.trans (by rw [c]))))
    (Fin.ext c)

variable {ι : Type} {β : Type}

-- β keeps all other bits, in particular the selected residual orbits and mark.
theorem charge (s : Nat) (ok : (ι → Nat) → β → Prop)
    (down : ∀ x y w, (∀ i, y i ≤ x i) → ok x w → ok y w)
    (a b : ι → Nat) (v : ι → Nat × Fin s) (w : β)
    (top : ∀ i, (v i).1 ≤ b i) (width : ∀ i, s*b i ≤ (s+1)*a i)
    (possible : ok a w) :
    ok (fun i => (encode s (v i)).1) w :=
  down a _ w (fun i => below s (a i) (b i) (v i) (top i) (width i)) possible

theorem inject (s : Nat) (p q : ι → Nat × Fin s) (x y : β)
    (same : ((fun i => encode s (p i)),x) = ((fun i => encode s (q i)),y)) :
    (p,x)=(q,y) := by
  have f := congrArg Prod.fst same
  have z := congrArg Prod.snd same
  exact Prod.ext (funext fun i => recover s _ _ (congrFun f i)) z

#print axioms below
#print axioms recover
#print axioms charge
#print axioms inject

end PrismSwitchEnvelope
