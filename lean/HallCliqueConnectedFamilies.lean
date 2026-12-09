import Std.Tactic

namespace HallCliqueConnectedFamilies

/-- A walk stays in the family and uses pairs comparable in either direction. -/
inductive Walk {G : Type} (S : G → Prop) (below : G → G → Prop) : G → G → Prop where
  | stay {x} : Walk S below x x
  | next {x y z} : Walk S below x y → S y → S z → (below y z ∨ below z y) → Walk S below x z

variable {G W State : Type} [DecidableEq W]
def change (x y : W) := if x = y then 0 else 1

theorem constant_on_walk {family : G → Prop} {below : G → G → Prop}
    (word : G → W) (level : G → Nat) (k : Nat)
    (same : ∀ x, family x → level x = k)
    (step : ∀ x y, below x y → level x + change (word x) (word y) ≤ level y)
    {a b} (p : Walk family below a b) : word a = word b := by
  induction p with
  | stay => rfl
  | @next y z _ hy hz compare ih =>
    apply ih.trans
    apply Classical.byContradiction
    intro h
    rcases compare with hle | hle
    · have hstep := step y z hle
      simp [change, h, same y hy, same z hz] at hstep
      omega
    · have hstep := step z y hle
      simp [change, Ne.symm h, same y hy, same z hz] at hstep
      omega

/-- A certified product supplies a move for every common tagged word. The successor can
map different lower inputs to different dominating inputs in the former family. -/
theorem exceeds_dynamic_price
    (family : State → G → Prop) (price : State → Nat) (below : G → G → Prop)
    (word : G → W) (legal : G → W → Prop) (level : G → Nat)
    (inhabited : ∀ s, ∃ x, family s x)
    (connected : ∀ s x y, family s x → family s y → Walk (family s) below x y)
    (sound : ∀ x, legal x (word x))
    (lower : ∀ s x, family s x → price s ≤ level x)
    (step : ∀ x y, below x y → level x + change (word x) (word y) ≤ level y)
    (move : ∀ s w, (∀ x, family s x → word x = w) →
      ∃ t, price t + 1 = price s ∧
        ∀ y, family t y → ∃ x, family s x ∧ below y x ∧ ¬ legal y w)
    (s : State) : ∃ x, family s x ∧ price s < level x := by
  classical
  have uncapped : ∀ k s, price s = k → ¬ (∀ x, family s x → level x ≤ k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hk cap
      have flat : ∀ x, family s x → level x = k := fun x hx =>
        Nat.le_antisymm (cap x hx) (hk ▸ lower s x hx)
      obtain ⟨a, ha⟩ := inhabited s
      have same : ∀ x, family s x → word x = word a := fun x hx =>
        constant_on_walk word level k flat step (connected s x a hx ha)
      obtain ⟨t, smaller, dom⟩ := move s (word a) same
      apply ih (price t) (by omega) t rfl
      intro y hy
      obtain ⟨x, hx, le, bad⟩ := dom y hy
      have different : word y ≠ word x := by
        intro eq
        apply bad
        rw [← same x hx, ← eq]
        exact sound y
      have bound := step y x le
      simp [change, different, flat x hx] at bound
      omega
  apply Classical.byContradiction
  intro denied
  apply uncapped (price s) s rfl
  intro x hx
  exact Nat.le_of_not_gt (fun h => denied ⟨x, hx, h⟩)

#print axioms constant_on_walk
#print axioms exceeds_dynamic_price
end HallCliqueConnectedFamilies
