import PhysicalPnp.PlanarSpinGrid
import PhysicalPnp.ChainDecoration
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact planar layout of equally weighted mismatch chains replacing the
unit checks of the rectangular verifier. Horizontal equality edges become
straight paths. Other terms keep a local first check and use private horizontal
tracks. A conditional flip of the horizontal auxiliary bits preserves energy.
The fine rectangle has the original height and multiplies the width by one
plus the auxiliary length. A local input truth table can involve four bits
including its first auxiliary. Each violated check costs one unit. -/

namespace PhysicalPnp.DecoratedLayout

open PlanarSpinGrid (Problem Bit Term State)
open HotChain (Spins mismatch)

abbrev Spin (v m n : ℕ) := Bit v m ⊕ Term v m × Fin n
abbrev Configuration (v m n : ℕ) := Spin v m n → Bool
abbrev Field (v m n : ℕ) := State v m × (Term v m → Spins n)

def base (x : Configuration v m n) : State v m := fun b => x (.inl b)
def aux (x : Configuration v m n) (f : Term v m) (k : Fin n) : Bool := x (.inr (f,k))
def failure (D : Problem v m) (a : State v m) (f : Term v m) := !(PlanarSpinGrid.check D a f)

theorem source_cost (D : Problem v m) (a : State v m) :
    ChainDecoration.baseEnergy (failure D) a = PlanarSpinGrid.energy D a := by
  simp [ChainDecoration.base_eq_card,PlanarSpinGrid.energy,failure]

private def mask (a : State v m) : Term v m → Bool
  | .horizontal i j => a (.horizontal i j.succ)
  | _ => false

/-- Only auxiliary coordinates of stretched horizontal equality edges change.
The right endpoint of such an edge selects whether its whole chain is flipped. -/
def layoutEquiv (v m n : ℕ) : Field v m n ≃ Configuration v m n where
  toFun z
    | .inl b => z.1 b
    | .inr (f,k) => xor (z.2 f k) (mask z.1 f)
  invFun x := (base x,fun f k => xor (aux x f k) (mask (base x) f))
  left_inv z := by
    refine Prod.ext ?_ ?_
    · rfl
    funext f k
    change xor (xor (z.2 f k) (mask z.1 f)) (mask z.1 f) = _
    cases z.2 f k <;> cases mask z.1 f <;> rfl
  right_inv x := by
    funext b
    rcases b with b|⟨f,k⟩
    · rfl
    · change xor (xor (aux x f k) (mask (base x) f)) (mask (base x) f) = aux x f k
      cases aux x f k <;> cases mask (base x) f <;> rfl

theorem layout_base (z : Field v m n) : base (layoutEquiv v m n z) = z.1 := rfl

def left (D : Problem v m) (x : Configuration v m n) : Term v m → Bool
  | .horizontal i j => base x (.horizontal i j.castSucc)
  | f => failure D (base x) f

def right (x : Configuration v m n) : Term v m → Bool
  | .horizontal i j => base x (.horizontal i j.succ)
  | _ => false

private theorem shifted (n : ℕ) (l r b : Bool) (x : Spins n) :
    HotChain.energy n (xor l b) (xor r b) (fun k => xor (x k) b) = HotChain.energy n l r x := by
  have bond (u v : Bool) : mismatch (xor u b) (xor v b) = mismatch u v := by
    cases u <;> cases v <;> cases b <;> rfl
  induction n generalizing l with
  | zero => exact bond l r
  | succ n ih =>
    simp only [HotChain.energy, bond, Fin.tail]
    exact congrArg (mismatch l (x 0) + ·) (ih (x 0) (Fin.tail x))

private theorem ends (D : Problem v m) (z : Field v m n) (f : Term v m) :
    left D (layoutEquiv v m n z) f = xor (failure D z.1 f) (mask z.1 f) ∧
    right (layoutEquiv v m n z) f = xor false (mask z.1 f) := by
  cases f with
  | horizontal i j =>
    change z.1 (.horizontal i j.castSucc) = xor (!(z.1 (.horizontal i j.castSucc) == z.1 (.horizontal i j.succ)))
          (z.1 (.horizontal i j.succ)) ∧ z.1 (.horizontal i j.succ) = xor false (z.1 (.horizontal i j.succ))
    cases z.1 (.horizontal i j.castSucc) <;> cases z.1 (.horizontal i j.succ) <;> decide
  | _ => simp [left,right,mask,layout_base]

def Bond : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ Fin n ⊕ Unit

instance (n : ℕ) : Fintype (Bond n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n => exact inferInstanceAs (Fintype (Unit ⊕ Fin n ⊕ Unit))

/-- For positive auxiliary length the bonds meet the first auxiliary,
each consecutive pair, and the last endpoint, in that order. -/
def bondCost (D : Problem v m) : (n : ℕ) → Configuration v m n → Term v m → Bond n → ℕ
  | 0, x, f, _ => mismatch (left D x f) (right x f)
  | _+1, x, f, .inl _ => mismatch (left D x f) (aux x f 0)
  | _+1, x, f, .inr (.inl k) => mismatch (aux x f k.castSucc) (aux x f k.succ)
  | n+1, x, f, .inr (.inr _) => mismatch (aux x f (Fin.last n)) (right x f)

def energy (D : Problem v m) (n : ℕ) (x : Configuration v m n) :=
  ∑ f : Term v m, ∑ b : Bond n, bondCost D n x f b

private theorem split_chain (n : ℕ) (l r : Bool) (s : Spins (n+1)) :
    HotChain.energy (n+1) l r s = mismatch l (s 0) +
      ((∑ k : Fin n, mismatch (s k.castSucc) (s k.succ)) + mismatch (s (Fin.last n)) r) := by
  induction n generalizing l with
  | zero => simp [HotChain.energy,Fin.tail]
  | succ n ih =>
    rw [HotChain.energy,ih,Fin.sum_univ_succ]
    simp [Fin.tail,Fin.succ_last,Fin.succ_castSucc]
    omega

theorem term_energy (D : Problem v m) (n : ℕ) (x : Configuration v m n) (f : Term v m) :
    (∑ b : Bond n, bondCost D n x f b) = HotChain.energy n (left D x f) (right x f) (aux x f) := by
  cases n with
  | zero => change (∑ _ : Unit, _) = _; simp [bondCost,HotChain.energy]
  | succ n =>
    change (∑ b : Unit ⊕ Fin n ⊕ Unit, bondCost D (n+1) x f b) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,bondCost]
    exact (split_chain n _ _ _).symm

/-- This is equality of individual energies under an explicit bijection, for
every logical assignment and every excited or unexcited auxiliary record. -/
theorem layout_energy (D : Problem v m) (n : ℕ) (z : Field v m n) :
    energy D n (layoutEquiv v m n z) = ChainDecoration.decoratedEnergy n (failure D) z := by
  apply Finset.sum_congr rfl
  intro f _
  rw [term_energy,(ends D z f).1,(ends D z f).2]
  exact shifted n (failure D z.1 f) false (mask z.1 f) (z.2 f)

abbrev Sector (i : Fin v) (m n : ℕ) (b : Bool) :=
  {x : Configuration v m n // base x (.horizontal i 0)=b}

/-- Reading any original boundary spin commutes with the change of coordinates. -/
def sectorEquiv (i : Fin v) (m n : ℕ) (b : Bool) :
    PlanarSpinGrid.Sector i m b × ChainDecoration.Aux (Term v m) n ≃ Sector i m n b where
  toFun z := ⟨layoutEquiv v m n (z.1.val,z.2),z.1.property⟩
  invFun x := (⟨base x.val,x.property⟩,((layoutEquiv v m n).symm x.val).2)
  left_inv z := by
    refine Prod.ext (Subtype.ext rfl) ?_
    exact congrArg (fun a : Field v m n => a.2) ((layoutEquiv v m n).symm_apply_apply (z.1.val,z.2))
  right_inv x := Subtype.ext ((layoutEquiv v m n).apply_symm_apply x.val)

theorem sector_partition (D : Problem v m) (i : Fin v) (b : Bool) (n : ℕ) (z : ℚ) :
    Gibbs.partition (fun x : Sector i m n b => energy D n x.val) z =
      Gibbs.partition (ChainDecoration.decoratedEnergy n (fun a : PlanarSpinGrid.Sector i m b =>
        failure D a.val)) z := by
  unfold Gibbs.partition
  rw [← (sectorEquiv i m n b).sum_comp (fun x : Sector i m n b => z^energy D n x.val)]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (z^·) (layout_energy D n (x.1.val,x.2))

theorem unit_cost (D : Problem v m) (n : ℕ) (x : Configuration v m n) (f : Term v m) (b : Bond n) :
    bondCost D n x f b ≤ 1 := by
  have one (a c : Bool) : mismatch a c≤1 := by cases a <;> cases c <;> decide
  cases n with
  | zero => exact one _ _
  | succ n => rcases b with _|(_|_) <;> exact one _ _

abbrev Rectangle (v m n : ℕ) := Fin (v+1) × Fin ((m+1)*(n+1))
abbrev Tile (v m n : ℕ) := PlanarSpinGrid.Site v m × Fin (n+1)

def flatten (v m n : ℕ) : Tile v m n ≃ Rectangle v m n :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)

def anchor (D : Problem v m) : Term v m → PlanarSpinGrid.Site v m
  | .horizontal i j => (i.succ,j.castSucc)
  | .vertical i j _ => (i.castSucc,j.succ)
  | .bind j k => ((D.port j k).elim 0 Fin.succ,j.succ)
  | .gate j => (0,j.succ)

def offset (k : Fin n) : Term v m → Fin (n+1)
  | .horizontal _ _ => k.succ
  | _ => k.castSucc

def coordinates (D : Problem v m) : Spin v m n → Tile v m n
  | .inl b => (PlanarSpinGrid.loc b,0)
  | .inr (f,k) => (anchor D f,offset k f)

def place (D : Problem v m) (s : Spin v m n) : Rectangle v m n := flatten v m n (coordinates D s)

inductive Track
  | original (k : Fin 4)
  | horizontal
  | vertical (k : Fin 3)
  | bind (k : Fin 3)
  | gate
  deriving DecidableEq, Fintype

def track : Spin v m n → Track
  | .inl b => .original (PlanarSpinGrid.channel b)
  | .inr (.horizontal _ _,_) => .horizontal
  | .inr (.vertical _ _ k,_) => .vertical k
  | .inr (.bind _ k,_) => .bind k
  | .inr (.gate _,_) => .gate

theorem layout_injective (D : Problem v m) (n : ℕ) :
    Function.Injective (fun s : Spin v m n => (place D s,track s)) := by
  intro a b h
  have atSite := (flatten v m n).injective (congrArg Prod.fst h)
  have atTrack := congrArg Prod.snd h
  change coordinates D a = coordinates D b at atSite
  change track a = track b at atTrack
  rcases a with a|⟨f,k⟩ <;> rcases b with b|⟨g,l⟩
  · have loc : PlanarSpinGrid.loc a = PlanarSpinGrid.loc b := congrArg (fun z : Tile v m n => z.1) atSite
    have slot : PlanarSpinGrid.channel a = PlanarSpinGrid.channel b := Track.original.inj atTrack
    exact congrArg Sum.inl (PlanarSpinGrid.layout_injective v m (Prod.ext loc slot))
  · cases g <;> cases atTrack
  · cases f <;> cases atTrack
  · cases f <;> cases g <;> simp_all [coordinates,anchor,offset,track]

theorem site_capacity (D : Problem v m) (p : Rectangle v m n) :
    (Finset.univ.filter (fun b : Spin v m n => place D b=p)).card ≤ 12 := by
  let slot (b : {s : Spin v m n // place D s=p}) := track b.val
  have inj : Function.Injective slot := by
    intro a b eq
    exact Subtype.ext (layout_injective D n (Prod.ext (a.property.trans b.property.symm) eq))
  simpa [Fintype.card_subtype,show Fintype.card Track=12 by decide] using Fintype.card_le_of_injective slot inj

theorem area (v m n : ℕ) : Fintype.card (Rectangle v m n) = (v+1)*((m+1)*(n+1)) := by simp [Rectangle]

theorem bond_count (n : ℕ) : Fintype.card (Bond n) = n+1 := by
  cases n with
  | zero => rfl
  | succ n => change Fintype.card (Unit ⊕ Fin n ⊕ Unit) = _; simp; omega

theorem term_count (v m n : ℕ) : Fintype.card (Term v m × Bond n) = PlanarSpinGrid.cap v m*(n+1) := by
  rw [Fintype.card_prod,PlanarSpinGrid.term_count,bond_count]

theorem spin_count (v m n : ℕ) :
    Fintype.card (Spin v m n) = Fintype.card (Bit v m) + PlanarSpinGrid.cap v m*n := by
  simp [Spin,Fintype.card_sum,PlanarSpinGrid.term_count]

private def leftBits (D : Problem v m) : Term v m → List (Bit v m)
  | .horizontal i j => [.horizontal i j.castSucc]
  | f => PlanarSpinGrid.support D f

private def rightBits : Term v m → List (Bit v m)
  | .horizontal i j => [.horizontal i j.succ]
  | _ => []

def support (D : Problem v m) : (n : ℕ) → Term v m → Bond n → List (Spin v m n)
  | 0, f, _ => (leftBits D f ++ rightBits f).map Sum.inl
  | _+1, f, .inl _ => (leftBits D f).map Sum.inl ++ [.inr (f,0)]
  | _+1, f, .inr (.inl k) => [.inr (f,k.castSucc),.inr (f,k.succ)]
  | n+1, f, .inr (.inr _) => .inr (f,Fin.last n) :: (rightBits f).map Sum.inl

private theorem left_agrees (D : Problem v m) (x y : Configuration v m n) (f : Term v m)
    (a : ∀ b ∈ leftBits D f, base x b=base y b) : left D x f=left D y f := by
  cases f with
  | horizontal i j => exact a _ (by simp [leftBits])
  | _ => exact congrArg Bool.not (PlanarSpinGrid.check_local D _ (base x) (base y) a)

private theorem right_agrees (x y : Configuration v m n) (f : Term v m)
    (a : ∀ b ∈ rightBits f, base x b=base y b) : right x f=right y f := by
  cases f with
  | horizontal i j => exact a _ (by simp [rightBits])
  | _ => rfl

theorem cost_local (D : Problem v m) (n : ℕ) (f : Term v m) (b : Bond n) (x y : Configuration v m n)
    (agree : ∀ s ∈ support D n f b, x s=y s) : bondCost D n x f b = bondCost D n y f b := by
  cases n with
  | zero =>
    apply congrArg₂ mismatch
    · exact left_agrees D x y f fun z h => agree (.inl z) (by simp [support,h])
    · exact right_agrees x y f fun z h => agree (.inl z) (by simp [support,h])
  | succ n =>
    rcases b with _|k|_
    · apply congrArg₂ mismatch
      · exact left_agrees D x y f fun z h => agree (.inl z) (by simp [support,h])
      · exact agree _ (by simp [support])
    · exact congrArg₂ mismatch (agree _ (by simp [support])) (agree _ (by simp [support]))
    · apply congrArg₂ mismatch
      · exact agree _ (by simp [support])
      · exact right_agrees x y f fun z h => agree (.inl z) (by simp [support,h])

def Near (p q : Rectangle v m n) :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val ≤ 1

private theorem row_coordinate (D : Problem v m) (s : Spin v m n) :
    (place D s).1.val = (coordinates D s).1.1.val := rfl

private theorem column_coordinate (D : Problem v m) (s : Spin v m n) :
    (place D s).2.val = (coordinates D s).2.val+(n+1)*(coordinates D s).1.2.val := rfl

private theorem zero_support (D : Problem v m) (f : Term v m) (b : Bond 0) :
    support D 0 f b = (PlanarSpinGrid.support D f).map Sum.inl := by
  cases f <;> simp [support,leftBits,rightBits,PlanarSpinGrid.support]

def firstBond : (n : ℕ) → Bond n
  | 0 => ()
  | _+1 => .inl ()

private theorem old_support (D : Problem v m) (n : ℕ) (f : Term v m) (b : Bond n) (a : Bit v m)
    (h : Sum.inl a ∈ support D n f b) : a ∈ PlanarSpinGrid.support D f := by
  have split : leftBits D f ++ rightBits f = PlanarSpinGrid.support D f := by
    cases f <;> simp [leftBits,rightBits,PlanarSpinGrid.support]
  rw [← split,List.mem_append]
  cases n with
  | zero => simpa [support] using h
  | succ n =>
    rcases b with _|k|_
    · exact Or.inl (by simpa [support] using h)
    · simp [support] at h
    · exact Or.inr (by simpa [support] using h)

/-- A boundary readout is incident to exactly the first bond in its stretched
horizontal wire, even when the auxiliary length is zero. -/
theorem reference_incident_iff (D : Problem v m) (hm : 0<m) (i : Fin v) (n : ℕ) (f : Term v m)
    (b : Bond n) : Sum.inl (.horizontal i 0) ∈ support D n f b ↔
      f=.horizontal i ⟨0,hm⟩ ∧ b=firstBond n := by
  have fixed (j : ℕ) (c : Bond j) : Sum.inl (.horizontal i 0) ∈ support D j (.horizontal i ⟨0,hm⟩) c
      ↔ c=firstBond j := by
    have nz : (0 : Fin (m+1)) ≠ (⟨0,hm⟩ : Fin m).succ := (Fin.succ_ne_zero _).symm
    cases j with
    | zero => cases c; simp [support,leftBits,rightBits,firstBond]
    | succ j => rcases c with ⟨⟩|k|⟨⟩ <;> simp [support,leftBits,rightBits,firstBond,nz]
  constructor
  · intro inside
    obtain rfl := (PlanarSpinGrid.boundary_incident_iff D hm i f).mp (old_support D n f b _ inside)
    exact ⟨rfl,(fixed n b).mp inside⟩
  · rintro ⟨rfl,rfl⟩
    exact (fixed n _).mpr rfl

def referenceNeighbor (hm : 0<m) (i : Fin v) : (n : ℕ) → Spin v m n
  | 0 => .inl (.horizontal i (⟨0,hm⟩ : Fin m).succ)
  | _+1 => .inr (.horizontal i ⟨0,hm⟩,0)

theorem reference_bond (D : Problem v m) (hm : 0<m) (i : Fin v) (n : ℕ) (x : Configuration v m n) :
    bondCost D n x (.horizontal i ⟨0,hm⟩) (firstBond n) =
      mismatch (base x (.horizontal i 0)) (x (referenceNeighbor hm i n)) := by
  cases n <;> rfl

local macro "geometry" : tactic =>
  `(tactic| (simp_all [Near,row_coordinate,column_coordinate,coordinates,PlanarSpinGrid.loc,
    anchor,offset,Nat.dist,Nat.mul_succ] <;> omega))

/-- Every pair of spins used by a physical bond is on the same square-lattice
site or on adjacent sites. This includes the input predicate of the first bond. -/
theorem nearest_neighbor (D : Problem v m) (n : ℕ) (f : Term v m) (b : Bond n) (x y : Spin v m n)
    (hx : x∈support D n f b) (hy : y∈support D n f b) : Near (place D x) (place D y) := by
  cases n with
  | zero =>
    rw [zero_support] at hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    simpa [Near,row_coordinate,column_coordinate,coordinates,PlanarSpinGrid.near] using
      PlanarSpinGrid.support_near D f a c ha hc
  | succ n =>
    rcases b with _|k|_
    · cases f with
      | horizontal i j =>
        simp [support,leftBits] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> geometry
      | vertical i j p =>
        simp [support,leftBits,PlanarSpinGrid.support] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> geometry
      | bind j p =>
        cases h : D.port j p with
        | none =>
          simp [support,leftBits,PlanarSpinGrid.support,h] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> geometry
        | some i =>
          simp [support,leftBits,PlanarSpinGrid.support,h] at hx hy
          rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> geometry
      | gate j =>
        simp [support,leftBits,PlanarSpinGrid.support] at hx hy
        rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> geometry
    · simp [support] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases f <;> geometry
    · cases f with
      | horizontal i j =>
        simp [support,rightBits] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> geometry
      | vertical i j p => simp [support,rightBits] at hx hy; subst x; subst y; geometry
      | bind j p => simp [support,rightBits] at hx hy; subst x; subst y; geometry
      | gate j => simp [support,rightBits] at hx hy; subst x; subst y; geometry

theorem arity_le (D : Problem v m) (n : ℕ) (f : Term v m) (b : Bond n) :
    (support D n f b).length ≤ 4 := by
  cases n with
  | zero => rw [zero_support,List.length_map]; exact (PlanarSpinGrid.arity_le D f).trans (by decide)
  | succ n =>
    rcases b with _|k|_
    · cases f with
      | horizontal i j => simp [support,leftBits]
      | _ => simpa [support,leftBits] using PlanarSpinGrid.arity_le D _
    · simp [support]
    · cases f <;> simp [support,rightBits]

end PhysicalPnp.DecoratedLayout
