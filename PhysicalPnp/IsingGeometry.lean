import PhysicalPnp.DecoratedLayout

/-! Square-lattice routes for nine signed pair slots per primitive grid check.
Each wire gets a straight path. Each onsite pair gets an outward and returning
path within its own tile, with separate tracks for the two passes. -/

namespace PhysicalPnp.IsingLayout

open PlanarSpinGrid (Bit Term Site State Problem)

abbrev Edge (v m : ℕ) := Term v m × Fin 9
abbrev Spin (v m n : ℕ) := Bit v m ⊕ Edge v m × Fin n
abbrev Configuration (v m n : ℕ) := Spin v m n → Bool
abbrev Field (v m n : ℕ) := State v m × ChainDecoration.Aux (Edge v m) n

def base (x : Configuration v m n) : State v m := fun b => x (.inl b)
def aux (x : Configuration v m n) (e : Edge v m) (k : Fin n) := x (.inr (e,k))

def fieldEquiv (v m n : ℕ) : Field v m n ≃ Configuration v m n where
  toFun z
    | .inl b => z.1 b
    | .inr (e,k) => z.2 e k
  invFun x := (base x,aux x)
  left_inv _ := rfl
  right_inv x := by funext s; rcases s with b|⟨e,k⟩ <;> rfl

theorem field_base (z : Field v m n) : base (fieldEquiv v m n z) = z.1 := rfl

abbrev Rectangle (v m n : ℕ) := Fin ((v+1)*(n+1)) × Fin ((m+1)*(n+1))
abbrev Tile (v m n : ℕ) := (Fin (v+1) × Fin (n+1)) × (Fin (m+1) × Fin (n+1))

def flatten (v m n : ℕ) : Tile v m n ≃ Rectangle v m n :=
  Equiv.prodCongr finProdFinEquiv finProdFinEquiv

abbrev anchor := @DecoratedLayout.anchor

def terminal (D : Problem v m) (f : Term v m) : Bool → Site v m
  | false => anchor D f
  | true => match f with
    | .horizontal i j => (i.succ,j.succ)
    | .vertical i j _ => (i.succ,j.succ)
    | g => anchor D g

def rise (k : Fin n) : Fin (n+1) := ⟨min (k.val+1) (n-k.val),by have := k.isLt; omega⟩
def returning (k : Fin n) := decide (n-k.val < k.val+1)

private theorem rise_injective (k l : Fin n) (h : rise k=rise l) (d : returning k=returning l) : k=l := by
  have eq := congrArg Fin.val h
  change min (k.val+1) (n-k.val) = min (l.val+1) (n-l.val) at eq
  apply Fin.ext
  have hk := k.isLt
  have hl := l.isLt
  by_cases p : n-k.val < k.val+1 <;> by_cases q : n-l.val < l.val+1 <;>
    simp [returning,p,q] at d <;> omega

def tile (D : Problem v m) : Spin v m n → Tile v m n
  | .inl b => (((PlanarSpinGrid.loc b).1,0),((PlanarSpinGrid.loc b).2,0))
  | .inr ((f,_),k) =>
    let a := anchor D f
    match f with
    | .horizontal _ _ => ((a.1,0),(a.2,k.succ))
    | .vertical _ _ _ => ((a.1,k.succ),(a.2,0))
    | _ => ((a.1,0),(a.2,rise k))

def place (D : Problem v m) (s : Spin v m n) : Rectangle v m n := flatten v m n (tile D s)

inductive Track
  | original (k : Fin 4)
  | horizontal (slot : Fin 9)
  | vertical (p : Fin 3) (slot : Fin 9)
  | bind (p : Fin 3) (slot : Fin 9) (back : Bool)
  | gate (slot : Fin 9) (back : Bool)
  deriving DecidableEq, Fintype

def track : Spin v m n → Track
  | .inl b => .original (PlanarSpinGrid.channel b)
  | .inr ((.horizontal _ _,s),_) => .horizontal s
  | .inr ((.vertical _ _ p,s),_) => .vertical p s
  | .inr ((.bind _ p,s),k) => .bind p s (returning k)
  | .inr ((.gate _,s),k) => .gate s (returning k)

theorem layout_injective (D : Problem v m) (n : ℕ) :
    Function.Injective (fun b : Spin v m n => (place D b,track b)) := by
  intro a b same
  have p := (flatten v m n).injective (congrArg Prod.fst same)
  have t := congrArg Prod.snd same
  change tile D a=tile D b at p
  change track a=track b at t
  rcases a with a|⟨⟨f,s⟩,k⟩ <;> rcases b with b|⟨⟨g,u⟩,l⟩
  · have loc := congrArg (fun a : Tile v m n => (a.1.1,a.2.1)) p
    exact congrArg Sum.inl (PlanarSpinGrid.layout_injective v m (Prod.ext loc (Track.original.inj t)))
  · cases g <;> cases t
  · cases f <;> cases t
  · cases f <;> cases g <;> simp [tile,track,anchor,DecoratedLayout.anchor] at t p ⊢
    all_goals first | tauto | have sameK : k=l := rise_injective _ _ (by tauto) (by tauto); tauto

theorem site_capacity (D : Problem v m) (a : Rectangle v m n) :
    (Finset.univ.filter (fun s : Spin v m n => place D s=a)).card ≤ 112 := by
  let slot (b : {s : Spin v m n // place D s=a}) := track b.val
  have inj : Function.Injective slot := by
    intro u w eq
    exact Subtype.ext (layout_injective D n (Prod.ext (u.property.trans w.property.symm) eq))
  simpa [Fintype.card_subtype,show Fintype.card Track = 112 by decide] using Fintype.card_le_of_injective slot inj

theorem area (v m n : ℕ) : Fintype.card (Rectangle v m n) = ((v+1)*(n+1))*((m+1)*(n+1)) := by
  simp [Rectangle]

theorem edge_count (v m : ℕ) : Fintype.card (Edge v m) = PlanarSpinGrid.cap v m*9 := by
  simp [Edge,PlanarSpinGrid.term_count]

theorem spin_count (v m n : ℕ) :
    Fintype.card (Spin v m n) = Fintype.card (Bit v m) + PlanarSpinGrid.cap v m*9*n := by
  simp only [Spin,Fintype.card_sum,Fintype.card_prod,PlanarSpinGrid.term_count,Fintype.card_fin]

/-- Station zero and station n+1 are the endpoints. The n interior stations
are the auxiliary spins. Coordinates are expressed in unit lattice spacings. -/
def path (D : Problem v m) (n : ℕ) (f : Term v m) (t : ℕ) : ℕ × ℕ :=
  let r := (n+1)*(anchor D f).1.val
  let c := (n+1)*(anchor D f).2.val
  match f with
  | .horizontal _ _ => (r,c+t)
  | .vertical _ _ _ => (r+t,c)
  | _ => (r,c+min t (n+1-t))

def point (p : Rectangle v m n) := (p.1.val,p.2.val)

def origin (n : ℕ) (s : Site v m) := ((n+1)*s.1.val,(n+1)*s.2.val)

theorem place_base (D : Problem v m) (n : ℕ) (a : Bit v m) :
    point (place D (Sum.inl (β := Edge v m × Fin n) a))=origin n (PlanarSpinGrid.loc a) := by
  change (0+(n+1)*_,0+(n+1)*_) = _
  simp [origin]

theorem place_aux (D : Problem v m) (e : Edge v m) (k : Fin n) :
    point (place D (.inr (e,k)))=path D n e.1 (k.val+1) := by
  rcases e with ⟨f,s⟩
  cases f <;> change ( _+(n+1)*_, _+(n+1)*_) = _
  all_goals simp [path,tile,rise,Nat.add_comm]

theorem first (D : Problem v m) (f : Term v m) (n : ℕ) :
    path D n f 0 = origin n (terminal D f false) := by
  cases f <;> simp [path,origin,terminal]

theorem last (D : Problem v m) (f : Term v m) (n : ℕ) :
    path D n f (n+1) = origin n (terminal D f true) := by
  cases f <;> simp [path,origin,terminal,anchor,DecoratedLayout.anchor,Nat.mul_succ]

def Near (p q : ℕ × ℕ) := Nat.dist p.1 q.1 + Nat.dist p.2 q.2 ≤ 1

theorem successive (D : Problem v m) (n : ℕ) (f : Term v m) (t : ℕ) :
    Near (path D n f t) (path D n f (t+1)) := by
  cases f <;> simp [Near,path,Nat.dist] <;> omega

end PhysicalPnp.IsingLayout
