import Std.Tactic

/-!
The deletion induction. S is the current set of available switches, indexed by I.
The six corners are Bool × Fin 3. Vertical and horizontal edges denote their
equal-price intersections. Geometry and the deletion game supply the input
laws below. A certificate at a corner can come from a DIFFERENT slice.
-/
namespace TwoHallRowsThroughArbitrarySwitches

abbrev Col := Fin 3
abbrev Corner := Bool × Col

inductive Meet where
  | v : Col → Meet
  | h : Bool → Col → Col → Meet

def touch (c : Corner) : Meet → Prop
  | .v j => c.2 = j
  | .h i j k => j ≠ k ∧ c.1 = i ∧ (c.2 = j ∨ c.2 = k)

inductive Answer (I W : Type) where
  | row : W → Answer I W
  | col : W → Answer I W
  | bit : I → Answer I W

variable {S I W : Type}

structure Grid (S I W : Type) where
  base : S → Nat
  erase : S → I → S
  active : S → I → Prop
  corner : S → Corner → Nat
  level : S → Meet → Nat
  name : S → Corner → Answer I W
  report : S → Meet → Answer I W
  a : Bool → W
  b : Col → W

variable (g : Grid S I W)

def cheap (s : S) (e : Meet) := g.level s e = g.base s

def high (s : S) (e : Meet) := g.base s < g.level s e

def previous (t s : S) := ∃ j, g.active t j ∧ g.erase t j = s

def source (s : S) (c : Corner) (w : Answer I W) :=
  (g.corner s c ≤ g.base s + 1 ∧ g.name s c = w) ∨
  ∃ t, previous g t s ∧ ∀ e, touch c e → cheap g t e ∧ g.report t e = w

def covered (s : S) := ∀ c, ∃ w, source g s c w

structure Laws : Prop where
  distinctA : g.a true ≠ g.a false
  distinctB : ∀ j k, j ≠ k → g.b j ≠ g.b k
  step : ∀ s x, g.active s x → g.base (g.erase s x) + 1 = g.base s
  absent : ∀ s x, g.active s x → ¬g.active (g.erase s x) x
  stays : ∀ s x y, g.active s x → g.active s y → x ≠ y → g.active (g.erase s x) y
  commute : ∀ s x y, g.erase (g.erase s x) y = g.erase (g.erase s y) x
  floor : ∀ s e, g.base s ≤ g.level s e
  paid : ∀ s e x, g.report s e = .bit x → g.active s x
  cap : ∀ s c e, touch c e → g.level s e ≤ g.corner s c
  tie : ∀ s c e, touch c e → g.level s e = g.corner s c → g.report s e = g.name s c
  lost : ∀ s c x, g.active s x → g.name s c = .bit x →
    g.corner (g.erase s x) c < g.corner s c
  drop : ∀ s e x, g.active s x → g.level (g.erase s x) e ≤ g.level s e
  same : ∀ s e x, g.active s x → g.level (g.erase s x) e = g.level s e →
    g.report (g.erase s x) e = g.report s e
  agree : ∀ s c, (∀ e, touch c e → cheap g s e) →
    ∃ w, ∀ e, touch c e → g.report s e = w
  vertical : ∀ s, ∃ j k, j ≠ k ∧ high g s (.v j) ∧ high g s (.v k)
  horizontal : ∀ s j k, j ≠ k → ∃ i, high g s (.h i j k)
  rows : ∀ s i j k u, j ≠ k → source g s (i, j) (.row u) →
    source g s (i, k) (.row u) → u = g.a i
  cols : ∀ s j u, source g s (true, j) (.col u) →
    source g s (false, j) (.col u) → u = g.b j

variable {g} (h : Laws g)
include h

/-- Coming from one step above costs exactly the same as a bounded corner. -/
theorem read {s c e w} (src : source g s c w) (inc : touch c e) (hi : high g s e) :
    g.report s e = w := by
  unfold high at hi
  rcases src with ⟨top, rfl⟩ | ⟨t, ⟨x, hx, rfl⟩, all⟩
  · have cap := h.cap s c e inc
    exact h.tie s c e inc (by omega)
  · obtain ⟨low, lab⟩ := all e inc
    unfold cheap at low
    have st := h.step t x hx
    have le := h.drop t e x hx
    exact (h.same t e x hx (by omega)).trans lab

/-- An isolated corner is covered by the former slice. At a high meet,
delete the common singleton in both the current and the certifying slices. -/
theorem preserve {s x} (ok : covered g s) (hx : g.active s x)
    (shared : ∀ c e, touch c e → high g s e → g.report s e = .bit x) :
    covered g (g.erase s x) := by
  intro c
  by_cases hi : ∃ e, touch c e ∧ high g s e
  · obtain ⟨e, inc, heavy⟩ := hi
    obtain ⟨w, cert⟩ := ok c
    have eq := (read h cert inc heavy).symm.trans (shared c e inc heavy)
    subst w
    rcases cert with ⟨bounded, chosen⟩ | ⟨t, ⟨j, hj, rfl⟩, all⟩
    · have st := h.step s x hx
      have dec := h.lost s c x hx chosen
      exact ⟨_, Or.inl ⟨by omega, rfl⟩⟩
    · have tx := h.paid t e x (all e inc).2
      have ne : x ≠ j := by
        rintro rfl
        exact h.absent t x hj hx
      have lo : ∀ m, touch c m → cheap g (g.erase t x) m := by
        intro m touchM
        obtain ⟨pr, answer⟩ := all m touchM
        have st := h.step t x tx
        have le := h.drop t m x tx
        have ge := h.floor (g.erase t x) m
        have neq : g.level (g.erase t x) m ≠ g.level t m := by
          intro eq
          exact h.absent t x tx (h.paid _ m x ((h.same t m x tx eq).trans answer))
        unfold cheap at *
        omega
      obtain ⟨a, ha⟩ := h.agree _ c lo
      exact ⟨a, Or.inr ⟨g.erase t x, ⟨j, h.stays t x j tx hj ne, h.commute t x j⟩,
        fun m hm => ⟨lo m hm, ha m hm⟩⟩⟩
  · have lo : ∀ m, touch c m → cheap g s m := by
      intro m inc
      exact Nat.le_antisymm (Nat.le_of_not_gt (fun highM => hi ⟨m, inc, highM⟩)) (h.floor s m)
    obtain ⟨a, ha⟩ := h.agree _ c lo
    exact ⟨a, Or.inr ⟨s, ⟨x, hx, rfl⟩, fun m hm => ⟨lo m hm, ha m hm⟩⟩⟩

/-- Two verticals and a horizontal for each pair of columns force
one available switch to account for every high intersection. -/
theorem common {s} (ok : covered g s) :
    ∃ x, g.active s x ∧ ∀ c e, touch c e → high g s e → g.report s e = .bit x := by
  obtain ⟨j, k, ne, vj, vk⟩ := h.vertical s
  have atV {i l} (highV : high g s (.v l)) : source g s (i, l) (g.report s (.v l)) := by
    obtain ⟨w, hw⟩ := ok (i, l)
    have eq := read h hw (e := .v l) rfl highV
    exact eq.symm ▸ hw
  obtain ⟨i, crossH⟩ := h.horizontal s j k ne
  have eq : g.report s (.v j) = g.report s (.v k) := by
    have l := read h (atV (i := i) vj) (e := .h i j k) ⟨ne, rfl, Or.inl rfl⟩ crossH
    have r := read h (atV (i := i) vk) (e := .h i j k) ⟨ne, rfl, Or.inr rfl⟩ crossH
    exact l.symm.trans r
  have jcol : ∀ i, source g s (i, j) (g.report s (.v j)) := fun _ => atV vj
  have kcol : ∀ i, source g s (i, k) (g.report s (.v j)) := by
    intro l
    rw [eq]
    exact atV vk
  have choice : ∃ x, g.report s (.v j) = .bit x := by
    cases law : g.report s (.v j) with
    | bit x => exact ⟨x, rfl⟩
    | row w =>
      rw [law] at jcol kcol
      have forced := fun i => h.rows s i j k w ne (jcol i) (kcol i)
      exact (h.distinctA ((forced true).symm.trans (forced false))).elim
    | col w =>
      rw [law] at jcol kcol
      have a := h.cols s j w (jcol true) (jcol false)
      have b := h.cols s k w (kcol true) (kcol false)
      exact (h.distinctB j k ne (a.symm.trans b)).elim
  obtain ⟨x, hx⟩ := choice
  refine ⟨x, h.paid s _ _ hx, ?_⟩
  have connect {r l t} (diff : l ≠ t) (pos : high g s (.h r l t)) :
      g.report s (.h r l t) = .bit x := by
    have hit : j = l ∨ j = t ∨ k = l ∨ k = t := by
      exact (show ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
        a = c ∨ a = d ∨ b = c ∨ b = d from by decide) j k l t ne diff
    rcases hit with jl | jt | kl | kt
    · exact (read h (jcol r) (e := .h r l t) ⟨diff, rfl, Or.inl jl⟩ pos).trans hx
    · exact (read h (jcol r) (e := .h r l t) ⟨diff, rfl, Or.inr jt⟩ pos).trans hx
    · exact (read h (kcol r) (e := .h r l t) ⟨diff, rfl, Or.inl kl⟩ pos).trans hx
    · exact (read h (kcol r) (e := .h r l t) ⟨diff, rfl, Or.inr kt⟩ pos).trans hx
  intro c e inc pos
  cases e with
  | h r l t => exact connect inc.1 pos
  | v l =>
    by_cases jl : j = l
    · exact jl ▸ hx
    obtain ⟨r, adj⟩ := h.horizontal s j l jl
    have lab := read h (atV (i := r) pos) (e := .h r j l) ⟨jl, rfl, Or.inr rfl⟩ adj
    exact lab.symm.trans (connect jl adj)

theorem impossible {s} (ok : covered g s) : False := by
  suffices ∀ n t, g.base t ≤ n → covered g t → False from this _ s (Nat.le_refl _) ok
  intro n
  induction n with
  | zero =>
    intro t le good
    obtain ⟨x, hx, _⟩ := common h good
    have st := h.step t x hx
    omega
  | succ n ih =>
    intro t le good
    obtain ⟨x, hx, forced⟩ := common h good
    have st := h.step t x hx
    exact ih _ (by omega) (preserve h good hx forced)

theorem peak {s} : ∃ c, g.base s + 2 ≤ g.corner s c := by
  apply Classical.byContradiction
  intro absent
  apply impossible h (s := s)
  intro c
  have small : ¬g.base s + 2 ≤ g.corner s c := fun reach => absent ⟨c, reach⟩
  exact ⟨_, Or.inl ⟨by omega, rfl⟩⟩

#print axioms read
#print axioms common
#print axioms preserve
#print axioms impossible
#print axioms peak

end TwoHallRowsThroughArbitrarySwitches
