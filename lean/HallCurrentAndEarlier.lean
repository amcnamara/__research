import DescendingHallCompanions

/-!
Restrict only the settings currently reached by descent. Witnesses of
the earlier bound are allowed to range over the entire original ideal.
-/
namespace HallCurrentAndEarlier
open DescendingHallCompanions

variable {S W T V C M : Type} {g : Game S W} {h : Game T V}

structure Reach (g : Game S W) (ok : S → Prop) : Prop where
  refl : ∀ x, g.sub x x
  mono : ∀ x y, g.sub x y → g.cost x ≤ g.cost y
  step : ∀ x w, ok x → g.legal x w → ∃ a, ok a ∧ lower g x a w ∧
    ∀ y, g.sub x y → g.cost y ≤ g.cost x + 1 →
      ∃ b, lower g y b w ∧ g.sub a b

variable {ok : S → Prop} {admitT : T → Prop}

theorem pair (left : Reach g ok) (right : Reach h admitT) :
    Reach (join g h) (fun x => ok x.1 ∧ admitT x.2) := by
  constructor
  · exact fun _ => ⟨left.refl _, right.refl _⟩
  · exact fun _ _ le => Nat.add_le_add (left.mono _ _ le.1) (right.mono _ _ le.2)
  · rintro ⟨s,t⟩ (w|v) ⟨sOK,tOK⟩ legal
    · obtain ⟨a,aOK,hstep,lifts⟩ := left.step s w sOK legal
      refine ⟨(a,t),⟨aOK,tOK⟩,⟨⟨hstep.1,right.refl t⟩,?_,hstep.2.2⟩,?_⟩
      · exact Nat.add_right_comm (g.cost a) (h.cost t) 1 |>.trans
          (congrArg (· + h.cost t) hstep.2.1)
      · rintro ⟨y,z⟩ ⟨sy,tz⟩ cap
        change g.cost y + h.cost z ≤ g.cost s + h.cost t + 1 at cap
        have := right.mono t z tz
        obtain ⟨b,child,ab⟩ := lifts y sy (by omega)
        refine ⟨(b,z),⟨⟨child.1,right.refl z⟩,?_,child.2.2⟩,ab,tz⟩
        exact (Nat.add_right_comm _ _ _).trans (congrArg (· + h.cost z) child.2.1)
    · obtain ⟨a,aOK,hstep,lifts⟩ := right.step t v tOK legal
      refine ⟨(s,a),⟨sOK,aOK⟩,⟨⟨left.refl s,hstep.1⟩,?_,hstep.2.2⟩,?_⟩
      · exact (Nat.add_assoc _ _ _).trans (congrArg (g.cost s + ·) hstep.2.1)
      · rintro ⟨y,z⟩ ⟨sy,tz⟩ cap
        change g.cost y + h.cost z ≤ g.cost s + h.cost t + 1 at cap
        have := left.mono s y sy
        obtain ⟨b,child,ab⟩ := lifts z tz (by omega)
        refine ⟨(y,b),⟨⟨left.refl y,child.1⟩,?_,child.2.2⟩,sy,ab⟩
        exact (Nat.add_assoc _ _ _).trans (congrArg (g.cost y + ·) child.2.1)

variable {d : Grid S W C M} (law : Reach g ok) (table : GridLaws g d)
include law table

theorem descend {x} (reach : ok x) (cert : covered g d x) :
    ∃ a, ok a ∧ g.cost a < g.cost x ∧ covered g d a := by
  obtain ⟨w, paid, report⟩ := table.forced x cert
  obtain ⟨a, nextOK, step, liftLoss⟩ := law.step x w reach paid
  have cost := step.2.1
  refine ⟨a, nextOK, by omega, ?_⟩
  intro c
  by_cases seen : ∃ m, d.touches c m ∧ high g d x m
  · obtain ⟨m, hit, hi⟩ := seen
    have here := report c m hit hi
    rcases cert c with direct | ⟨y, above, low⟩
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

theorem price (x : S) (reach : ok x) : ∃ c, d.offset + g.cost x + 2 ≤ d.corner x c := by
  have impossible : ∀ n y, g.cost y ≤ n → ok y → covered g d y → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y le hy cy
      obtain ⟨a,ha,lt,ca⟩ := descend law table hy cy
      exact ih _ (Nat.lt_of_lt_of_le lt le) a (Nat.le_refl _) ha ca
  apply Classical.byContradiction
  intro avoids
  apply impossible _ x (Nat.le_refl _) reach
  intro c
  have no : ¬d.offset + g.cost x + 2 ≤ d.corner x c := fun b => avoids ⟨c,b⟩
  exact Or.inl (by omega)

#print axioms pair
#print axioms descend
#print axioms price

end HallCurrentAndEarlier
