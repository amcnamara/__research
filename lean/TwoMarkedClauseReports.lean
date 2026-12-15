import Mathlib

/-! Here r is the target relative to the sign, rest is the conjunction
of the other rows, and v is the original bit whose two counts compete. -/
namespace TwoMarkedClauseReports

def ordinary (r b z x rest : Bool) :=
  ((!r || b || x) && (!r || b || !x) &&
   (r || !b || x) && (r || !b || !x) &&
   (!r || !b || x) && (!r || !b || !x) &&
   (r || b || !z) && rest)

def marked (a b x v : Bool) := (!x || b || (v != a))

def accepted (a r b z x v rest : Bool) :=
  ordinary r b z x rest && marked false b x v && marked true b x v && (v == a)

def onlyOne (a r b z x v rest : Bool) :=
  ordinary r b z x rest && !(marked a b x v) && marked (!a) b x v

theorem flip (a r b z x v rest : Bool) :
    accepted a r b z x v rest = onlyOne a r b z (!x) v rest := by
  decide +revert

theorem counts {α : Type} [Fintype α] (f : α → α) (hf : Function.Involutive f)
    (a : Bool) (r b z x v rest : α → Bool)
    (same : ∀ i, (r (f i), b (f i), z (f i), x (f i), v (f i), rest (f i)) =
       (r i, b i, z i, !(x i), v i, rest i)) :
    (Finset.univ.filter (fun i => accepted a (r i) (b i) (z i) (x i) (v i) (rest i))).card =
    (Finset.univ.filter (fun i => onlyOne a (r i) (b i) (z i) (x i) (v i) (rest i))).card := by
  apply Finset.card_bijective f hf.bijective
  intro i
  have h := same i
  simp only [Prod.mk.injEq] at h
  obtain ⟨hr,hb,hz,hx,hv,ht⟩ := h
  simp only [Finset.mem_filter, Finset.mem_univ, hr,hb,hz,hx,hv,ht, flip]

/-- Two wins on each first-choice singleton, one on each neutral report. -/
theorem fair (n a b : ℝ) (hn : 0 < n) :
    (1 / 2 ≤ (2 * b + (n - a - b)) / (2 * n)) ↔ a ≤ b := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*n)]
  constructor <;> intro h <;> linarith only [h]

/-- The six ordinary failures contribute three whole eighths.
In the remaining two eighths the vote is balanced before the two flips. -/
theorem deterministic (n a b : ℝ) (hn : 0 < n) :
    (1 / 2 ≤ (3*(n/8)+2*(n/16)+b-a)/n) ↔ a ≤ b := by
  rw [le_div_iff₀ hn]
  constructor <;> intro h <;> linarith only [h]

/-- The common anchors cancel and the extra assignment breaks every tie. -/
theorem majority (a k : ℤ) :
    (1 + (2*k-a) + 1 < 1 + a ↔ k < a) ∧
     1 + (2*k-a) + 1 ≠ 1 + a := by omega

/-- Additive, unconditioned density approximations with a one-sided error. -/
theorem slack (a b l u δ : ℝ) (ha : a ≤ l + δ) (hb : u ≤ b) (pick : l ≤ u) :
    1 / 2 - δ / 2 ≤ 1 / 2 + (b - a) / 2 := by
  linarith only [ha, hb, pick]

#print axioms flip
#print axioms counts
#print axioms fair
#print axioms deterministic
#print axioms majority
#print axioms slack
end TwoMarkedClauseReports
