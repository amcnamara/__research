import Std.Tactic

/- Intersect two different tests at the same paid prefix. -/
namespace PairedHallProjections

structure Level (X : Type) where
  height : Nat
  reply : Option X

variable {X : Type}

def below (v u : Level X) :=
  v.height ≤ u.height ∧ (v.reply ≠ u.reply → v.height < u.height)

theorem same {v u : Level X} {k : Nat} (d : below v u)
    (low : k ≤ v.height) (cap : u.height ≤ k) : v.reply = u.reply := by
  apply Classical.byContradiction
  intro diff
  have := d.2 diff
  omega

/-- t and r are high complementary projections. A retained extension
has a P parent p and a Q parent q. At q the two layer heights agree,
so q keeps the ordinary answer from the disabled layer b. -/
theorem ordinary {t r p q b : Level X} {k : Nat}
    (tHigh : k ≤ t.height) (rHigh : k ≤ r.height)
    (tP : below t p) (rP : below r p) (rQ : below r q)
    (pCap : p.height ≤ k) (qCap : q.height ≤ k)
    (off : below b q) (tie : b.height = q.height)
    (actual : b.reply ≠ none) : t.reply ≠ none := by
  have tp := same tP tHigh pCap
  have rp := same rP rHigh pCap
  have rq := same rQ rHigh qCap
  have bq := same off (Nat.le_of_eq tie.symm) (Nat.le_refl q.height)
  rw [tp, ← rp, rq, ← bq]
  exact actual

/-- At most one exceptional setting is allowed. Any two different
high settings include one with a common ordinary report. -/
theorem one {A : Type} (exception : A) (common high : A → Prop)
    (paid : ∀ a, high a → a ≠ exception → common a)
    {a b : A} (ab : a ≠ b) (ha : high a) (hb : high b) :
    common a ∨ common b := by
  by_cases e : a = exception
  · exact Or.inr (paid b hb (fun h => ab (e.trans h.symm)))
  · exact Or.inl (paid a ha e)

#print axioms same
#print axioms ordinary
#print axioms one
end PairedHallProjections
