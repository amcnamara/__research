import Std.Tactic

/-! An unspecified coordinate represents the intersection of two holes.
The finite profile test supplies a path through common departures and
two opposing fixed values somewhere among the witnesses for each side.
-/
namespace HallPartialDepartures

variable {I S W : Type} (v : S → I → Option Bool) (o : I → Bool)

def leaves (x : S) (i : I) := v x i = some (!o i)
def away (x : S) := ∃ i, leaves v o x i

inductive path : S → S → Prop where
  | start (x) : path x x
  | step {x y z i} : path x y → leaves v o y i → leaves v o z i → path x z

theorem common (name : S → W)
    (share : ∀ x y i, leaves v o x i → leaves v o y i → name x = name y)
    {x y} (h : path v o x y) : name x = name y := by
  induction h with
  | start => rfl
  | step _ ha hb ih => exact ih.trans (share _ _ _ ha hb)

def conflict (x y : S) := ∃ j, v x j = some false ∧ v y j = some true

theorem outside (name : S → W) (localAt : I → W → Prop)
    (fav : I → Bool → W) (distinct : ∀ i, fav i false ≠ fav i true)
    (connected : ∀ x y, away v o x → away v o y → path v o x y)
    (both : ∀ i b, ∃ x y, away v o x ∧ away v o y ∧ v x i = some b ∧
      v y i = some b ∧ conflict v x y)
    (share : ∀ x y i, leaves v o x i → leaves v o y i → name x = name y)
    (forced : ∀ i b x y, v x i = some b → v y i = some b → conflict v x y →
      name x = name y → localAt i (name x) → name x = fav i b)
    {z} (hz : away v o z) (i : I) : ¬ localAt i (name z) := by
  intro h
  have one (b : Bool) : name z = fav i b := by
    obtain ⟨x, y, hx, hy, ex, ey, c⟩ := both i b
    have zx := common v o name share (connected z x hz hx)
    have xy := common v o name share (connected x y hx hy)
    exact zx.trans (forced i b x y ex ey c xy (zx ▸ h))
  exact distinct i ((one false).symm.trans (one true))

#print axioms common
#print axioms outside

end HallPartialDepartures
