import PhysicalPnp.ConeLoaderTable
import PhysicalPnp.TapeSweep

/-! Two virtual coordinates share each positive physical tape cell. -/

namespace PhysicalPnp.ConeLoader

structure Cell (a k : ℕ) where
  original : Mark
  origin : Bool
  clock : Symbol a
  east : Option (Symbol k)
  west : Option (Symbol k)

def Cell.index (a k : ℕ) :
    Cell a k ≃ Fin ((4*2)*((4+a)*((4+k+1)*(4+k+1)))) :=
  let product : Cell a k ≃ (Mark × Bool) × Symbol a × Option (Symbol k) × Option (Symbol k) :=
    ⟨fun c => ((c.original,c.origin),c.clock,c.east,c.west),
     fun c => ⟨c.1.1,c.1.2,c.2.1,c.2.2.1,c.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  let slot := (symbolIndex k).optionCongr.trans (finSuccEquiv _).symm
  product.trans ((((markIndex.prodCongr finTwoEquiv.symm).trans finProdFinEquiv).prodCongr
    (((symbolIndex a).prodCongr ((slot.prodCongr slot).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finProdFinEquiv)

def foldPos (j : ℤ) := if j < 0 then -j else j

def Cell.atSide (c : Cell a k) (load : Bool → Mark → Symbol k) (west : Bool) : Symbol k :=
  if west then c.west.getD (load false .blank) else c.east.getD (load c.origin c.original)

def Cell.put (c : Cell a k) (west : Bool) (s : Symbol k) : Cell a k :=
  if west then { c with west := some s } else { c with east := some s }

@[simp] theorem Cell.atSide_put (c : Cell a k) (load : Bool → Mark → Symbol k) (w v : Bool)
    (s : Symbol k) : (c.put w s).atSide load v = if v = w then s else c.atSide load v := by
  cases w <;> cases v <;> rfl

@[simp] theorem Cell.put_origin (c : Cell a k) (w : Bool) (s : Symbol k) :
    (c.put w s).origin = c.origin := by cases w <;> rfl

def virtualTape (load : Bool → Mark → Symbol k) (physical : ℤ → Cell a k) (j : ℤ) : Symbol k :=
  (physical (foldPos j)).atSide load (decide (j<0))

/-- Updating one half of a folded square changes exactly one virtual tape position. -/
theorem virtual_write (load : Bool → Mark → Symbol k) (tape : ℤ → Cell a k) (j : ℤ) (s : Symbol k) :
    virtualTape load (Function.update tape (foldPos j) ((tape (foldPos j)).put (decide (j<0)) s)) =
      Function.update (virtualTape load tape) j s := by
  funext i
  by_cases eq : i=j
  · subst i; simp [virtualTape]
  · by_cases same : foldPos i = foldPos j
    · have sides : decide (i<0) ≠ decide (j<0) := by
        by_cases a : i<0 <;> by_cases b : j<0 <;> simp_all [foldPos]
      rw [Function.update_of_ne eq]
      unfold virtualTape
      rw [same, Function.update_self, Cell.atSide_put, if_neg sides]
    · simp [Function.update_of_ne eq, Function.update_of_ne same, virtualTape]

private def reverseMove : Direction → Direction
  | .left => .right
  | .right => .left
  | .stay => .stay

def foldedMove (west zero : Bool) (d : Direction) : Direction :=
  if zero then (if d = .left then .right else d) else if west then reverseMove d else d

def nextWest (west zero : Bool) (d : Direction) : Bool :=
  if zero then decide (d = .left) else west

/-- At the origin either incoming side flag is valid. -/
def SideOK (west : Bool) (j : ℤ) := j ≠ 0 → west = decide (j<0)

theorem zero_flag (j : ℤ) : decide (foldPos j = 0) = decide (j=0) := by
  by_cases h : j<0 <;> simp [foldPos, h]

theorem effective_side (j : ℤ) (west : Bool) (ok : SideOK west j) :
    (west && !decide (j=0)) = decide (j<0) := by
  by_cases h : j=0
  · simp [h]
  · simp [h, ok h]

theorem folded_move (j : ℤ) (west : Bool) (ok : SideOK west j) (d : Direction) :
    foldPos j + (foldedMove west (decide (j=0)) d).offset = foldPos (j+d.offset) ∧
    SideOK (nextWest west (decide (j=0)) d) (j+d.offset) := by
  by_cases zero : j=0
  · subst j; cases d <;> simp [SideOK, foldPos, foldedMove, nextWest, Direction.offset]
  have flag := ok zero
  by_cases neg : j<0 <;> cases d <;>
    simp_all [SideOK, foldedMove, foldPos, nextWest, reverseMove, Direction.offset] <;>
    split_ifs <;> omega

end PhysicalPnp.ConeLoader
