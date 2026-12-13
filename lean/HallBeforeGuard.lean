import Std.Tactic

namespace HallBeforeGuard

/- Heights count positive runs. Write step x y when x is a
restriction of y. No comparability of the two children is assumed. -/
structure Data (X W : Type) where
  step : X → X → Prop
  h : X → Nat
  name : X → W
  weak : ∀ {x y}, step x y → h x ≤ h y
  change : ∀ {x y}, step x y → name x ≠ name y → h x < h y

variable {X W : Type} (d : Data X W) (k : Nat)

theorem same {x y : X} (s : d.step x y) (l : k ≤ d.h x) (u : d.h y ≤ k) :
    d.name x = d.name y := by
  apply Classical.byContradiction
  intro diff
  have := d.change s diff
  omega

def mixed (p : X) :=
  ∃ x y, d.step p x ∧ d.step p y ∧ d.h x ≤ k+1 ∧ d.h y ≤ k+1 ∧
    d.name x ≠ d.name y

theorem cap {p : X} (m : mixed d k p) : d.h p ≤ k := by
  obtain ⟨x,y,px,py,hx,hy,ne⟩ := m
  apply Nat.le_of_not_lt
  intro bad
  exact ne ((same d (k+1) px bad hx).symm.trans (same d (k+1) py bad hy))

/-- At a disabled high, two different disabled parents cannot both
have height at most k. Otherwise a switched parent fixes a name,
which passes up to the unguarded enabled parent and then to a live
one-coordinate restriction of that parent. -/
def tested (anchor test : X) (w : W) :=
  mixed d (k-1) test ∨
  ∃ p z, mixed d k p ∧ d.step anchor p ∧ d.step test p ∧
    d.step test z ∧ d.h z ≤ k ∧ d.name z = w

theorem read {a t : X} {w : W} (live : k ≤ d.h a)
    (high : k ≤ d.h t) (pos : 0 < k) (ht : tested d k a t w) :
    d.name a = w := by
  rcases ht with both | ⟨p,z,m,ap,tp,tz,hz,hname⟩
  · have := cap d (k-1) both
    omega
  have hp := cap d k m
  exact (same d k ap live hp).trans ((same d k tp high hp).symm.trans
    ((same d k tz high hz).trans hname))

/-- The only untested assignment cannot account for both highs.
The anchor and the guarded test can be incomparable. -/
theorem panels {a : X} {w : W} (live : k ≤ d.h a) (pos : 0 < k)
    (t : Fin 8 → X) (except : Fin 8)
    (test : ∀ i, i ≠ except → tested d k a (t i) w)
    (highs : ∃ i j, i ≠ j ∧ k ≤ d.h (t i) ∧ k ≤ d.h (t j)) :
    d.name a = w := by
  obtain ⟨i,j,ne,hi,hj⟩ := highs
  by_cases e : i = except
  · exact read d k live hj pos (test j (fun u => ne (e.trans u.symm)))
  · exact read d k live hi pos (test i e)

/-- If each live symbol requires w, two new mixed parents cannot
both lose w at children with one of the two above its floor. -/
theorem conflict {w : W} (a : Bool → X) (p q : Bool → Bool → X)
    (either : ∃ b, k ≤ d.h (a b))
    (force : ∀ b, k ≤ d.h (a b) → d.name (a b) = w)
    (parents : ∀ b c, mixed d k (p b c) ∧ d.step (a b) (p b c))
    (loss : ∀ b c, d.step (q b c) (p b c) ∧ d.name (q b c) ≠ w)
    (opposite : ∀ b, ∃ c, k ≤ d.h (q b c)) : False := by
  obtain ⟨b,hb⟩ := either
  obtain ⟨c,hc⟩ := opposite b
  obtain ⟨mix,lower⟩ := parents b c
  obtain ⟨child,diff⟩ := loss b c
  have bound := cap d k mix
  exact diff ((same d k child hc bound).trans
    ((same d k lower hb bound).symm.trans (force b hb)))

#print axioms cap
#print axioms read
#print axioms panels
#print axioms conflict
end HallBeforeGuard
