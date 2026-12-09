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
      ∃ t, price s ≤ price t + 1 ∧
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
      have shrink : ∀ y, family t y → level y + 1 ≤ k := by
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
      obtain ⟨y, hy⟩ := inhabited t
      have bound := shrink y hy
      have floor := lower t y hy
      apply ih (price t) (by omega) t rfl
      intro z hz
      have hz' := shrink z hz
      omega
  apply Classical.byContradiction
  intro denied
  apply uncapped (price s) s rfl
  intro x hx
  exact Nat.le_of_not_gt (fun h => denied ⟨x, hx, h⟩)

/-- Keep one coordinate literally fixed throughout a walk in the anchor family. -/
theorem lift_walk_right {A B : Type} {S : A → Prop} {leA : A → A → Prop} {leB : B → B → Prop}
    (b : B) (refl : leB b b) {a a'} (path : Walk S leA a a') :
    Walk (fun p : A × B => S p.1 ∧ p.2 = b)
         (fun p q => leA p.1 q.1 ∧ leB p.2 q.2) (a,b) (a',b) := by
  induction path with
  | stay => exact .stay
  | next _ hx hy compare ih =>
    apply Walk.next ih ⟨hx,rfl⟩ ⟨hy,rfl⟩
    rcases compare with h | h
    · exact Or.inl ⟨h,refl⟩
    · exact Or.inr ⟨h,refl⟩

def legalTag {A B W V : Type} (la : A → W → Prop) (lb : B → V → Prop)
    (p : A × B) : Sum W V → Prop
  | .inl w => la p.1 w
  | .inr v => lb p.2 v

/-- The companion may have no legal report and zero price after its last deletion.
The anchor keeps every joint input positive. No phase invariance of the selector is assumed. -/
theorem anchor_with_companion {A B V : Type} [DecidableEq V]
    (family : State → A → Prop) (pa : State → Nat) (pb : B → Nat)
    (leA : A → A → Prop) (leB : B → B → Prop)
    (ra : ∀ x, leA x x) (rb : ∀ b, leB b b)
    (la : A → W → Prop) (lb : B → V → Prop)
    (word : A × B → Sum W V) (level : A × B → Nat)
    (has : ∀ s, ∃ x, family s x)
    (walk : ∀ s x y, family s x → family s y → Walk (family s) leA x y)
    (sound : ∀ p, legalTag la lb p (word p))
    (floor : ∀ s x b, family s x → pa s + pb b ≤ level (x,b))
    (step : ∀ p q : A × B, leA p.1 q.1 ∧ leB p.2 q.2 →
      level p + change (word p) (word q) ≤ level q)
    (anchor : ∀ s w, (∀ x, family s x → la x w) →
      ∃ t, pa s ≤ pa t + 1 ∧ ∀ y, family t y → ∃ x, family s x ∧ leA y x ∧ ¬ la y w)
    (reply : ∀ b v, lb b v → ∃ b', pb b ≤ pb b' + 1 ∧ leB b' b ∧ ¬ lb b' v)
    (s : State) (b : B) : ∃ x, family s x ∧ pa s + pb b < level (x,b) := by
  classical
  let fam := fun (t : State × B) (p : A × B) => family t.1 p.1 ∧ p.2 = t.2
  let price := fun (t : State × B) => pa t.1 + pb t.2
  let below := fun (p q : A × B) => leA p.1 q.1 ∧ leB p.2 q.2
  have result := exceeds_dynamic_price fam price below word (legalTag la lb) level
  have nonempty : ∀ t, ∃ p, fam t p := by
    intro t
    obtain ⟨x,hx⟩ := has t.1
    exact ⟨(x,t.2),hx,rfl⟩
  have connected : ∀ t p q, fam t p → fam t q → Walk (fam t) below p q := by
    rintro ⟨t,b'⟩ ⟨x,c⟩ ⟨y,d⟩ ⟨hx, hc⟩ ⟨hy, hd⟩
    change c = b' at hc
    change d = b' at hd
    subst c
    subst d
    exact lift_walk_right b' (rb b') (walk t x y hx hy)
  have lower : ∀ t p, fam t p → price t ≤ level p := by
    rintro ⟨t,b'⟩ ⟨x,c⟩ ⟨hx, hc⟩
    change c = b' at hc
    subst c
    exact floor t x b' hx
  have move : ∀ t w, (∀ p, fam t p → word p = w) →
      ∃ u, price t ≤ price u + 1 ∧
        ∀ p, fam u p → ∃ q, fam t q ∧ below p q ∧ ¬ legalTag la lb p w := by
    rintro ⟨t,b'⟩ w same
    cases w with
    | inl w =>
      have ok : ∀ x, family t x → la x w := by
        intro x hx
        have legal := sound (x,b')
        rw [same (x,b') ⟨hx,rfl⟩] at legal
        exact legal
      obtain ⟨u,hu,dom⟩ := anchor t w ok
      refine ⟨(u,b'), ?_, ?_⟩
      · dsimp [price]
        omega
      · rintro ⟨y,c⟩ ⟨hy,hc⟩
        change c = b' at hc
        subst c
        obtain ⟨x,hx,le,invalid⟩ := dom y hy
        exact ⟨(x,b'),⟨hx,rfl⟩,⟨le,rb b'⟩,invalid⟩
    | inr v =>
      obtain ⟨x,hx⟩ := has t
      have legal := sound (x,b')
      rw [same (x,b') ⟨hx,rfl⟩] at legal
      obtain ⟨d, hd, le, invalid⟩ := reply b' v legal
      refine ⟨(t,d), ?_, ?_⟩
      · dsimp [price]
        omega
      · rintro ⟨y,c⟩ ⟨hy,hc⟩
        change c = d at hc
        subst c
        exact ⟨(y,b'),⟨hy,rfl⟩,⟨ra y,le⟩,invalid⟩
  obtain ⟨⟨x,c⟩,⟨hx,hc⟩,large⟩ := result nonempty connected sound lower step move (s,b)
  change c = b at hc
  subst c
  exact ⟨x,hx,large⟩

#print axioms anchor_with_companion
#print axioms constant_on_walk
#print axioms exceeds_dynamic_price
end HallCliqueConnectedFamilies
