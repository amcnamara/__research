import Std

namespace FourTails

abbrev F := Fin 3
abbrev cell (x y z t : F) : Prop := x+y=z+t ∧ (x=y ∨ z=t)

abbrev pairs (a b c d : F) : Prop :=
  (a+b=0 ∧ c+d=0) ∨ (a+c=0 ∧ b+d=0) ∨ (a+d=0 ∧ b+c=0)

def active (x : F) : Nat := if x=0 then 0 else 1

theorem parity : ∀ a b c d : F, a+b+c+d=0 →
    (pairs a b c d ↔ (active a+active b+active c+active d)%2=0) := by decide

theorem left : ∀ s b t u d z : F,
    cell (0-s) b t s → cell 1 t u d → cell z (0-u) 1 b →
    u=s ∧ d=s ∧ z=0-s ∧ s≠0 := by decide

theorem middle : ∀ s x y r h : F, s≠0 →
    cell x y (0-s) r → cell r s x h →
    (y=0 ∨ h=0) ∧ y-h=s := by decide

private theorem tail : ∀ q k j : F, cell q (0-k) j k → j=q+k := by decide
private theorem head : ∀ a h p q : F, cell (0-a) h p q → p=h-a-q := by decide
private theorem wire : ∀ j w a v : F, cell j w a v → v=j+w-a := by decide

set_option maxHeartbeats 3000000 in
private theorem rest : ∀ q k w a y h : F,
    (y=0 ∨ h=0) → y≠h →
    cell (0-a) h (h-a-q) q → cell (q+k+w-a) (h-a-q) w y →
    cell (q+k) w a (q+k+w-a) → cell q (0-k) (q+k) k →
    a=0-h ∧ k=y := by decide

theorem right {q k w a y h p j v : F} (one : y=0 ∨ h=0)
    (diff : y≠h) (c0 : cell (0-a) h p q) (c4 : cell v p w y)
    (c5 : cell j w a v) (c6 : cell q (0-k) j k) : a=0-h ∧ k=y := by
  have ej := tail q k j c6
  have ep := head a h p q c0
  have ev := wire j w a v c5
  subst v
  subst j
  subst p
  exact rest q k w a y h one diff c0 c4 c5 c6

theorem forced (p q z r t s u d w y a v j k b x h : F)
    (c0 : cell (0-a) h p q) (c1 : cell x y z r)
    (c2 : cell (0-s) b t s) (c3 : cell 1 t u d)
    (c4 : cell v p w y) (c5 : cell j w a v)
    (c6 : cell q (0-k) j k) (c7 : cell z (0-u) 1 b)
    (c8 : cell r d x h) :
    s≠0 ∧ u=s ∧ ((a=s ∧ k=0) ∨ (a=0 ∧ k=s)) ∧ ¬pairs s u a k := by
  obtain ⟨hu,hd,hz,hs⟩ := left s b t u d z c2 c3 c7
  subst u
  subst d
  subst z
  obtain ⟨one,diff⟩ := middle s x y r h hs c1 c8
  have ne := (show ∀ s y h : F, s≠0 → y-h=s → y≠h by decide) s y h hs diff
  obtain ⟨ha,hk⟩ := right one ne c0 c4 c5 c6
  refine ⟨hs,rfl,?_⟩
  subst a
  subst k
  exact (show ∀ s y h : F, s≠0 → (y=0 ∨ h=0) → y-h=s →
    ((0-h=s ∧ y=0) ∨ (0-h=0 ∧ y=s)) ∧ ¬pairs s s (0-h) y by decide)
    s y h hs one diff

#print axioms parity
#print axioms forced

end FourTails
