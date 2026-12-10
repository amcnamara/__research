import Std.Tactic

namespace PlanarMatchingPrice

def Consistent {V : Type} (darts : V → V → Int → Prop) (potential : V → Int) : Prop :=
  ∀ a b w, darts a b w → potential b ≤ potential a + w

/-- Minima of two feasible integer price functions still obey every old dart bound. -/
theorem min_feasible {darts : V → V → Int → Prop} {p q : V → Int}
    (hp : Consistent darts p) (hq : Consistent darts q) :
    Consistent darts (fun v => min (p v) (q v)) := by
  intro a b w e
  change min (p b) (q b) ≤ min (p a) (q a) + w
  have pbound := hp a b w e
  have qbound := hq a b w e
  by_cases h : p a ≤ q a
  · rw [Int.min_eq_left h]
    exact Int.le_trans (Int.min_le_left _ _) pbound
  · have h' : q a ≤ p a := by omega
    rw [Int.min_eq_right h']
    exact Int.le_trans (Int.min_le_right _ _) qbound

/-- Add L→R of weight w. Distances from R are an old feasible potential with d(R)=0.
    If d(L)+w≥0, an explicit integral potential simultaneously meets all bounds. -/
theorem tighten {darts : V → V → Int → Prop} {p d : V → Int}
    (hp : Consistent darts p) (hd : Consistent darts d) (l r : V) (w : Int)
    (dr : d r = 0) (room : 0 ≤ d l + w) :
    ∃ q : V → Int, Consistent darts q ∧ q r ≤ q l + w := by
  let shifted := fun v => p l + w + d v
  have hs : Consistent darts shifted := by
    intro a b k edge
    have bound := hd a b k edge
    dsimp [shifted]
    omega
  refine ⟨fun v => min (p v) (shifted v), min_feasible hp hs, ?_⟩
  change min (p r) (shifted r) ≤ min (p l) (shifted l) + w
  have hl : p l ≤ shifted l := by dsimp [shifted]; omega
  rw [Int.min_eq_left hl]
  have hr := Int.min_le_right (p r) (shifted r)
  dsimp [shifted] at hr ⊢
  omega

/-- A path of weight at most −m in the other direction forbids occupation one. -/
theorem forced_edge_conflict (right left weight m : Int)
    (path_bound : left ≤ right + weight) (bad : weight ≤ -m) :
    ¬ (1 ≤ m + left - right) := by omega

#print axioms min_feasible
#print axioms tighten
#print axioms forced_edge_conflict
end PlanarMatchingPrice
