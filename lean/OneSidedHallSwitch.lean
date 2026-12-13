/- The no-switch obstruction is imported as an ordinary labeling
hypothesis. Guards are only tested at actual paid extensions. -/
namespace OneSidedHallSwitch

variable {Vertex Test Color : Type}
variable (ext : Test → Vertex → Prop) (paid : Vertex → Prop)
    (loss : Test → Color → Prop)

/-- A profile is usable when all its extensions agree and each paid
extension keeps a legal guard color. Empty profiles are allowed. -/
def ordinary (label : Vertex → Color) (t : Test) :=
  (∀ x y, ext t x → ext t y → label x = label y) ∧
  (∀ x, ext t x → paid x → ¬ loss t (label x))

/-- none denotes the enabled singleton. -/
def switched (label : Vertex → Option Color) (t : Test) :=
  (∀ x y, ext t x → ext t y → label x = label y) ∧
  (∀ x c, ext t x → paid x → label x = some c → ¬ loss t c)

theorem replace {label : Vertex → Option Color} {t : Test} (candidate : Color)
    (ok : switched ext paid loss label t)
    (side : ∀ x, ext t x → paid x → label x = none → ¬ loss t candidate) :
    ordinary ext paid loss (fun v => (label v).getD candidate) t := by
  constructor
  · intro x y hx hy
    exact congrArg (fun v => v.getD candidate) (ok.1 x y hx hy)
  · intro x hx hp
    change ¬ loss t ((label x).getD candidate)
    cases h : label x with
    | none => exact side x hx hp h
    | some c => exact ok.2 x c hx hp h

/-- Every ordinary replacement is actually forbidden by a high profile
with a paid switched extension. The demanded family need not be maximal. -/
theorem needed (high : Test → Prop) (label : Vertex → Option Color)
    (good : ∀ t, high t → switched ext paid loss label t)
    (blocked : ¬ ∃ f, ∀ t, high t → ordinary ext paid loss f t)
    (candidate : Color) :
    ∃ t x, high t ∧ ext t x ∧ paid x ∧ label x = none ∧ loss t candidate := by
  apply Classical.byContradiction
  intro no
  apply blocked
  refine ⟨fun v => (label v).getD candidate, ?_⟩
  intro t h
  apply replace ext paid loss candidate (good t h)
  exact fun x a b c d => no ⟨t, x, h, a, b, c, d⟩

#print axioms replace
#print axioms needed
end OneSidedHallSwitch
