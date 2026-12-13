import Std.Tactic

/-!
A companion supplies a loss below each earlier setting. The edges can differ.
The product theorem needs the law at equal local prices as well as adjacent
prices, since the other factor may account for the whole price gap.
-/
namespace DescendingHallCompanions

structure Game (S W : Type) where
  sub : S → S → Prop
  cost : S → Nat
  legal : S → W → Prop

variable {S W T V : Type} (g : Game S W) (h : Game T V)

def lower (x a : S) (w : W) :=
  g.sub a x ∧ g.cost a + 1 = g.cost x ∧ ¬ g.legal a w

def stable :=
  ∀ x w, g.legal x w → ∃ a, lower g x a w ∧
    ∀ y, g.sub x y → g.cost y ≤ g.cost x + 1 →
      ∃ b, lower g y b w ∧ g.sub a b

structure Laws : Prop where
  refl : ∀ x, g.sub x x
  mono : ∀ x y, g.sub x y → g.cost x ≤ g.cost y
  loss : stable g

def join : Game (S × T) (Sum W V) where
  sub x y := g.sub x.1 y.1 ∧ h.sub x.2 y.2
  cost x := g.cost x.1 + h.cost x.2
  legal x := Sum.elim (g.legal x.1) (h.legal x.2)

theorem product (left : Laws g) (right : Laws h) : Laws (join g h) := by
  constructor
  · exact fun x => ⟨left.refl _, right.refl _⟩
  · exact fun _ _ le => Nat.add_le_add (left.mono _ _ le.1) (right.mono _ _ le.2)
  · rintro ⟨s, t⟩ (w|v) ok
    · obtain ⟨a, ⟨ax, cost, absent⟩, lifts⟩ := left.loss s w ok
      refine ⟨(a,t), ⟨⟨ax, right.refl t⟩, ?_, absent⟩, ?_⟩
      · change g.cost a + h.cost t + 1 = g.cost s + h.cost t
        omega
      · rintro ⟨y,z⟩ ⟨sy,tz⟩ cap
        change g.cost y + h.cost z ≤ g.cost s + h.cost t + 1 at cap
        have tz' := right.mono t z tz
        obtain ⟨b, ⟨by', cb, no⟩, ab⟩ := lifts y sy (by omega)
        refine ⟨(b,z), ⟨⟨by', right.refl z⟩, ?_, no⟩, ab, tz⟩
        change g.cost b + h.cost z + 1 = g.cost y + h.cost z
        omega
    · obtain ⟨a, ⟨ax, cost, absent⟩, lifts⟩ := right.loss t v ok
      refine ⟨(s,a), ⟨⟨left.refl s, ax⟩, ?_, absent⟩, ?_⟩
      · change g.cost s + h.cost a + 1 = g.cost s + h.cost t
        omega
      · rintro ⟨y,z⟩ ⟨sy,tz⟩ cap
        change g.cost y + h.cost z ≤ g.cost s + h.cost t + 1 at cap
        have sy' := left.mono s y sy
        obtain ⟨b, ⟨bz, cb, no⟩, ab⟩ := lifts z tz (by omega)
        refine ⟨(y,b), ⟨⟨left.refl y, bz⟩, ?_, no⟩, sy, ab⟩
        change g.cost y + h.cost b + 1 = g.cost y + h.cost z
        omega

-- Word names here are the occupied rectangles, including the full square.
abbrev Mask := Fin 16

def square : Game Mask Mask where
  sub a x := a.val &&& x.val = a.val
  cost x := if x = 15 then 3 else if [7,11,13,14].contains x then 2
    else if [3,5,10,12].contains x then 1 else 0
  legal x w := [3,5,10,12,15].contains w ∧ w.val &&& x.val = w.val

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem two : Laws square := by
  constructor
  · unfold square
    dsimp
    decide
  · unfold square
    dsimp
    decide
  · unfold stable lower square
    dsimp
    simp only [← Classical.not_forall_not]
    decide

def singleton : Game Bool Unit where
  sub a x := a = true → x = true
  cost x := x.toNat
  legal x _ := x = true

theorem one : Laws singleton := by
  constructor
  · exact fun _ p => p
  · intro x y le
    cases x <;> cases y <;> simp_all [singleton]
  · intro x w ok
    change x = true at ok
    subst x
    refine ⟨false, ⟨by simp [singleton], rfl, by simp [singleton]⟩, ?_⟩
    intro y hy _
    have eq : y = true := hy rfl
    subst y
    exact ⟨false, ⟨by simp [singleton], rfl, by simp [singleton]⟩, fun p => p⟩

#print axioms product
#print axioms two
#print axioms one

/-!
The local geometry has one explicit role here. If every corner is bounded or
certified by cheap meets one price above, all high intersections force the
same companion word. "forced" is precisely this input to the induction.
The grid proof in the note supplies it, by the two rows and three columns.
-/
variable {C M : Type}

structure Grid (S W C M : Type) where
  offset : Nat
  touches : C → M → Prop
  corner : S → C → Nat
  meet : S → M → Nat
  atCorner : S → C → W → Prop
  atMeet : S → M → W → Prop

variable (d : Grid S W C M)

def cheap (x : S) (m : M) := d.meet x m = d.offset + g.cost x

def high (x : S) (m : M) := d.offset + g.cost x < d.meet x m

def previous (y x : S) := g.sub x y ∧ g.cost y = g.cost x + 1

def covered (x : S) :=
  ∀ c, d.corner x c ≤ d.offset + g.cost x + 1 ∨
    ∃ y, previous g y x ∧ ∀ m, d.touches c m → cheap g d y m

structure GridLaws : Prop where
  floor : ∀ x m, d.offset + g.cost x ≤ d.meet x m
  forced : ∀ x, covered g d x → ∃ w, g.legal x w ∧
    ∀ c m, d.touches c m → high g d x m → d.atMeet x m w
  readDirect : ∀ x c m w, d.touches c m → high g d x m → d.atMeet x m w →
    d.corner x c ≤ d.offset + g.cost x + 1 → d.atCorner x c w
  readPrior : ∀ x y c m w, d.touches c m → high g d x m → d.atMeet x m w →
    previous g y x → (∀ z, d.touches c z → cheap g d y z) →
    ∀ z, d.touches c z → d.atMeet y z w
  dropDirect : ∀ x a c w, lower g x a w → d.atCorner x c w → d.corner a c < d.corner x c
  dropPrior : ∀ y b m w, lower g y b w → d.atMeet y m w → d.meet b m < d.meet y m

variable {g d} (game : Laws g) (table : GridLaws g d)
include game table

theorem descend {x} (ok : covered g d x) :
    ∃ a, g.sub a x ∧ g.cost a + 1 = g.cost x ∧ covered g d a := by
  obtain ⟨w, paid, report⟩ := table.forced x ok
  obtain ⟨a, step, liftLoss⟩ := game.loss x w paid
  have cost := step.2.1
  refine ⟨a, step.1, cost, ?_⟩
  intro c
  by_cases seen : ∃ m, d.touches c m ∧ high g d x m
  · obtain ⟨m, hit, hi⟩ := seen
    have here := report c m hit hi
    rcases ok c with direct | ⟨y, above, low⟩
    · have dec := table.dropDirect x a c w step (table.readDirect x c m w hit hi here direct)
      left
      omega
    · have reports := table.readPrior x y c m w hit hi here above low
      obtain ⟨b, other, ab⟩ := liftLoss y above.1 (Nat.le_of_eq above.2)
      have cb := other.2.1
      have cy := above.2
      refine Or.inr ⟨b, ⟨ab, by omega⟩, ?_⟩
      intro z hz
      have dec := table.dropPrior y b z w other (reports z hz)
      have old := low z hz
      have lb := table.floor b z
      unfold cheap at *
      omega
  · refine Or.inr ⟨x, ⟨step.1, cost.symm⟩, ?_⟩
    intro m hit
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun hi => seen ⟨m, hit, hi⟩)) (table.floor x m)

theorem impossible {x} (ok : covered g d x) : False := by
  suffices ∀ n y, g.cost y ≤ n → covered g d y → False from this _ x (Nat.le_refl _) ok
  intro n
  induction n with
  | zero =>
    intro y low cert
    obtain ⟨a, _, cost, _⟩ := descend game table cert
    omega
  | succ n ih =>
    intro y low cert
    obtain ⟨a, _, cost, nextCert⟩ := descend game table cert
    exact ih a (by omega) nextCert

theorem peak (x : S) : ∃ c, d.offset + g.cost x + 2 ≤ d.corner x c := by
  apply Classical.byContradiction
  intro missing
  apply impossible game table (x := x)
  intro c
  have bound : ¬d.offset + g.cost x + 2 ≤ d.corner x c := fun q => missing ⟨c, q⟩
  exact Or.inl (by omega)

#print axioms descend
#print axioms impossible
#print axioms peak

end DescendingHallCompanions
