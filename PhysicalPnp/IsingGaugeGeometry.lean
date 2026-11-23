import PhysicalPnp.IsingLayout
import PhysicalPnp.PlanarCapacity

/-! Place a gauge at every coarse site and a private chain on each horizontal
and vertical gauge equality. These three channels share the existing rectangle. -/

namespace PhysicalPnp.IsingGaugeLayout

open PlanarSpinGrid (Problem Bit Site)
open IsingLayout (Rectangle Tile point origin Near)

abbrev Vertex (v m : ℕ) := Bit v m ⊕ Site v m
abbrev Tie (v m : ℕ) := (Fin (v+1) × Fin m) ⊕ (Fin v × Fin (m+1))
abbrev Edge (v m : ℕ) := IsingLayout.Edge v m ⊕ Tie v m
abbrev Spin (v m n : ℕ) := Vertex v m ⊕ Edge v m × Fin n
abbrev Configuration (v m n : ℕ) := Spin v m n → Bool
abbrev Field (v m n : ℕ) := (Vertex v m → Bool) × ChainDecoration.Aux (Edge v m) n

set_option synthInstance.maxSize 256 in
instance (v m n : ℕ) : Fintype (Configuration v m n) := inferInstanceAs (Fintype (Spin v m n → Bool))

def base (x : Configuration v m n) : Vertex v m → Bool := fun a => x (.inl a)
def aux (x : Configuration v m n) (e : Edge v m) (k : Fin n) := x (.inr (e,k))

def fieldEquiv (v m n : ℕ) : Field v m n ≃ Configuration v m n where
  toFun z
    | .inl b => z.1 b
    | .inr (e,k) => z.2 e k
  invFun x := (base x,aux x)
  left_inv _ := rfl
  right_inv x := by funext s; rcases s with b|⟨e,k⟩ <;> rfl

theorem field_base (z : Field v m n) : base (fieldEquiv v m n z)=z.1 := rfl

abbrev Added (v m n : ℕ) := Site v m ⊕ Tie v m × Fin n

/-- Separate the already routed spins and paths from the gauge additions. -/
def split (v m n : ℕ) : Spin v m n ≃ IsingLayout.Spin v m n ⊕ Added v m n where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr p) => .inr (.inl p)
    | .inr (.inl e,k) => .inl (.inr (e,k))
    | .inr (.inr t,k) => .inr (.inr (t,k))
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl p) => .inl (.inr p)
    | .inl (.inr (e,k)) => .inr (.inl e,k)
    | .inr (.inr (t,k)) => .inr (.inr t,k)
  left_inv s := by rcases s with (a|p)|⟨e|t,k⟩ <;> rfl
  right_inv s := by rcases s with (a|⟨e,k⟩)|(p|⟨t,k⟩) <;> rfl

private def addTile : Added v m n → Tile v m n
  | .inl (r,c) => ((r,0),(c,0))
  | .inr (.inl (r,c),k) => ((r,0),(c.castSucc,k.succ))
  | .inr (.inr (r,c),k) => ((r.castSucc,k.succ),(c,0))

inductive ExtraTrack | gauge | horizontal | vertical deriving DecidableEq, Fintype
abbrev Track := IsingLayout.Track ⊕ ExtraTrack

private def addTrack : Added v m n → ExtraTrack
  | .inl _ => .gauge
  | .inr (.inl _,_) => .horizontal
  | .inr (.inr _,_) => .vertical

def place (D : Problem v m) (s : Spin v m n) : Rectangle v m n :=
  match split v m n s with
  | .inl old => IsingLayout.place D old
  | .inr fresh => IsingLayout.flatten v m n (addTile fresh)

def track (s : Spin v m n) : Track := (split v m n s).map IsingLayout.track addTrack

theorem layout_injective (D : Problem v m) (n : ℕ) :
    Function.Injective (fun s : Spin v m n => (place D s,track s)) := by
  intro a b eq
  apply (split v m n).injective
  have atSite := congrArg Prod.fst eq
  have atTrack := congrArg Prod.snd eq
  change place D a=place D b at atSite
  change track a=track b at atTrack
  unfold place at atSite
  unfold track at atTrack
  generalize split v m n a = xa at atSite atTrack ⊢
  generalize split v m n b = xb at atSite atTrack ⊢
  rcases xa with u|u <;> rcases xb with w|w
  · exact congrArg Sum.inl (IsingLayout.layout_injective D n (Prod.ext atSite (Sum.inl.inj atTrack)))
  · cases atTrack
  · cases atTrack
  · have coord := (IsingLayout.flatten v m n).injective atSite
    have ch := Sum.inr.inj atTrack
    rcases u with ⟨r,c⟩|⟨⟨r,c⟩|⟨r,c⟩,k⟩ <;> rcases w with ⟨s,d⟩|⟨⟨s,d⟩|⟨s,d⟩,l⟩ <;>
      simp_all [addTile,addTrack]

theorem site_capacity (D : Problem v m) (p : Rectangle v m n) :
    (Finset.univ.filter (fun s : Spin v m n => place D s=p)).card ≤ 115 := by
  let ch (b : {s : Spin v m n // place D s=p}) := track b.val
  have inj : Function.Injective ch := by
    intro a b eq
    exact Subtype.ext (layout_injective D n (Prod.ext (a.property.trans b.property.symm) eq))
  simpa [Fintype.card_subtype,show Fintype.card Track=115 by decide] using Fintype.card_le_of_injective ch inj

def location : Vertex v m → Site v m := Sum.elim PlanarSpinGrid.loc id

def atTie : Tie v m → Bool → Site v m
  | .inl (r,c), false => (r,c.castSucc)
  | .inl (r,c), true => (r,c.succ)
  | .inr (r,c), false => (r.castSucc,c)
  | .inr (r,c), true => (r.succ,c)

def terminal (D : Problem v m) : Edge v m → Bool → Site v m
  | .inl e => IsingLayout.terminal D e.1
  | .inr t => atTie t

def path (D : Problem v m) (n : ℕ) : Edge v m → ℕ → ℕ × ℕ
  | .inl e => IsingLayout.path D n e.1
  | .inr (.inl (r,c)) => fun j => ((n+1)*r.val,(n+1)*c.val+j)
  | .inr (.inr (r,c)) => fun j => ((n+1)*r.val+j,(n+1)*c.val)

theorem first (D : Problem v m) (e : Edge v m) (n : ℕ) :
    path D n e 0=origin n (terminal D e false) := by
  rcases e with e|⟨r,c⟩|⟨r,c⟩
  · exact IsingLayout.first D e.1 n
  · rfl
  · rfl

theorem last (D : Problem v m) (e : Edge v m) (n : ℕ) :
    path D n e (n+1)=origin n (terminal D e true) := by
  rcases e with e|⟨r,c⟩|⟨r,c⟩
  · exact IsingLayout.last D e.1 n
  · simp [path,origin,terminal,atTie,Nat.mul_succ]
  · simp [path,origin,terminal,atTie,Nat.mul_succ]

theorem successive (D : Problem v m) (n : ℕ) (e : Edge v m) (j : ℕ) :
    Near (path D n e j) (path D n e (j+1)) := by
  rcases e with e|⟨r,c⟩|⟨r,c⟩
  · exact IsingLayout.successive D n e.1 j
  · simp [Near,path,Nat.dist]; omega
  · simp [Near,path,Nat.dist]; omega

theorem place_base (D : Problem v m) (n : ℕ) (a : Vertex v m) :
    point (place D (Sum.inl (β := Edge v m × Fin n) a))=origin n (location a) := by
  rcases a with a|p
  · exact IsingLayout.place_base D n a
  · change (0+(n+1)*_,0+(n+1)*_) = _
    simp [location,origin]

theorem place_aux (D : Problem v m) (e : Edge v m) (k : Fin n) :
    point (place D (.inr (e,k)))=path D n e (k.val+1) := by
  rcases e with e|⟨r,c⟩|⟨r,c⟩
  · exact IsingLayout.place_aux D e k
  · change (0+(n+1)*_,_+(n+1)*_) = _
    simp [path,Nat.add_comm]
  · change (_+(n+1)*_,0+(n+1)*_) = _
    simp [path,Nat.add_comm]

end PhysicalPnp.IsingGaugeLayout

namespace PhysicalPnp.RectangleRecords

open PlanarCapacity (Column column)
open AreaSimulation (Point boundary)

variable {X K : Type*}

def address (p : X → Fin h × Fin w) (track : X → K) (x : X) : Column × K :=
  (((p x).1.val,(p x).2.val),track x)

theorem address_injective (p : X → Fin h × Fin w) (track : X → K)
    (inj : Function.Injective fun x => (p x,track x)) : Function.Injective (address p track) := by
  intro a b eq
  have row := congrArg (fun z : Column × K => z.1.1) eq
  have col := congrArg (fun z : Column × K => z.1.2) eq
  exact inj (Prod.ext (Prod.ext (Fin.ext (Int.ofNat_inj.mp row)) (Fin.ext (Int.ofNat_inj.mp col)))
    (congrArg (fun z : Column × K => z.2) eq))

variable [Fintype X] [DecidableEq K]

def display (p : X → Fin h × Fin w) (track : X → K) (s : X → Bool) (c : Column) (k : K) :=
  decide (∃ x : X,address p track x=(c,k) ∧ s x=true)

theorem read_cell (p : X → Fin h × Fin w) (track : X → K) (inj : Function.Injective fun x => (p x,track x))
    (s : X → Bool) (x : X) : display p track s (address p track x).1 (track x)=s x := by
  apply Bool.eq_iff_iff.mpr
  simp only [display,decide_eq_true_eq]
  exact ⟨fun ⟨y,e,h⟩ => address_injective p track inj e ▸ h,fun h => ⟨x,rfl,h⟩⟩

variable [DecidableEq X] [Fintype K]

def snapshot (p : X → Fin h × Fin w) (track : X → K) (R : Finset Point) (s : X → Bool)
    (x : R) : Option (K → Bool) :=
  if x.val.2.2=0 then some (display p track s (column x.val)) else none

def observations (p : X → Fin h × Fin w) (track : X → K) (R : Finset Point) :
    Finset (R → Option (K → Bool)) :=
  Finset.univ.image (snapshot p track R)

def voxel (p : X → Fin h × Fin w) (x : X) : Point := (((p x).1.val:ℤ),((p x).2.val:ℤ),0)
def visible (p : X → Fin h × Fin w) (R : Finset Point) := Finset.univ.filter fun x : X => voxel p x ∈ R

omit [Fintype X] [DecidableEq K] [DecidableEq X] [Fintype K] in
private theorem point_of_address (p : X → Fin h × Fin w) (track : X → K) (x : X) (z : Point) (k : K)
    (zero : z.2.2=0) (eq : address p track x=(column z,k)) : voxel p x=z := by
  exact Prod.ext (congrArg (fun t : Column × K => t.1.1) eq)
    (Prod.ext (congrArg (fun t : Column × K => t.1.2) eq) zero.symm)

omit [DecidableEq X] [Fintype K] in
theorem snapshot_eq_iff (p : X → Fin h × Fin w) (track : X → K)
    (inj : Function.Injective fun x => (p x,track x)) (R : Finset Point) (s t : X → Bool) :
    snapshot p track R s=snapshot p track R t ↔ ∀ x, voxel p x ∈ R → s x=t x := by
  constructor
  · intro eq x mem
    have atCell : some (display p track s (address p track x).1)=
        some (display p track t (address p track x).1) := congrFun eq ⟨voxel p x,mem⟩
    simpa only [read_cell p track inj] using congrFun (Option.some.inj atCell) (track x)
  · intro agree
    funext z
    by_cases zero : z.val.2.2=0
    · simp only [snapshot,zero,if_true,Option.some.injEq]
      funext k
      apply Bool.eq_iff_iff.mpr
      simp only [display,decide_eq_true_eq]
      apply exists_congr
      intro x
      exact and_congr_right fun e => by rw [agree x ((point_of_address p track x z.val k zero e).symm ▸ z.property)]
    · simp [snapshot,zero]

def freeVisible (p : X → Fin h × Fin w) (R : Finset Point) (pins : X → Option Bool) :=
  (visible p R).filter fun x => pins x=none

def pinnedObservations (p : X → Fin h × Fin w) (track : X → K) (R : Finset Point) (pins : X → Option Bool) :=
  Finset.univ.image (fun s : X → Bool => snapshot p track R (fun x => (pins x).getD (s x)))

/-- Any collection of local pins is allowed. Count precisely the unfixed
Boolean spins whose physical voxel lies in the region. -/
theorem pinned_observation_count (p : X → Fin h × Fin w) (track : X → K)
    (inj : Function.Injective fun x => (p x,track x)) (R : Finset Point) (pins : X → Option Bool) :
    (pinnedObservations p track R pins).card=2^(freeVisible p R pins).card := by
  let free := freeVisible p R pins
  let extend (u : free → Bool) (x : X) := if hx : x ∈ free then u ⟨x,hx⟩ else false
  let draw (u : free → Bool) := snapshot p track R (fun x => (pins x).getD (extend u x))
  have inject : Function.Injective draw := by
    intro u w eq
    funext x
    have ⟨hx,unpinned⟩ := Finset.mem_filter.mp x.property
    have vals := (snapshot_eq_iff p track inj R _ _).mp eq x.val (Finset.mem_filter.mp hx).2
    simpa only [unpinned,Option.getD_none,extend,dif_pos x.property] using vals
  have all : pinnedObservations p track R pins=Finset.univ.image draw := by
    ext obs
    constructor
    · intro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨fun x => s x.val,Finset.mem_univ _,?_⟩
      apply (snapshot_eq_iff p track inj R _ _).mpr
      intro x hx
      cases eq : pins x with
      | some b => simp
      | none =>
        have mem : x ∈ free := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,eq⟩
        simp only [Option.getD_none,extend,dif_pos mem]
    · intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (extend u))
  rw [all,Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]

/-- With every spin free, empty slots, holes, and fixed cells off the plane
add no records. -/
theorem observation_count (p : X → Fin h × Fin w) (track : X → K)
    (inj : Function.Injective fun x => (p x,track x)) (R : Finset Point) :
    (observations p track R).card=2^(visible p R).card := by
  simpa [pinnedObservations,observations,freeVisible] using
    pinned_observation_count p track inj R (fun _ => none)

theorem log_observations (p : X → Fin h × Fin w) (track : X → K)
    (inj : Function.Injective fun x => (p x,track x)) (R : Finset Point) :
    Real.log (observations p track R).card = (visible p R).card*Real.log 2 := by
  rw [observation_count p track inj R,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

theorem entropy (p : X → Fin h × Fin w) (track : X → K) (R : Finset Point) {planck faceArea : ℝ}
    (hp : 0<planck) (scale : 2*planck*((Fintype.card K : ℝ)*Real.log 2) ≤ faceArea) :
    Real.log (observations p track R).card ≤ (boundary R).card*faceArea/(4*planck) := by
  have positive : 0<(observations p track R).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ : X => false))⟩
  have subset : observations p track R ⊆ PlanarCapacity.records (K → Bool) R := by
    rintro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact PlanarCapacity.snapshot _ R (display p track s)
  have bound := Real.log_le_log (by exact_mod_cast positive : 0<((observations p track R).card:ℝ))
    (by exact_mod_cast Finset.card_le_card subset :
      ((observations p track R).card:ℝ)≤(PlanarCapacity.records (K → Bool) R).card)
  apply bound.trans (PlanarCapacity.area_cap _ _ hp ?_)
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using scale

end PhysicalPnp.RectangleRecords

namespace PhysicalPnp.IsingLayout

theorem regional_entropy (D : PlanarSpinGrid.Problem v m) (n : ℕ) (R : Finset AreaSimulation.Point)
    {planck faceArea : ℝ} (hp : 0<planck) (scale : 224*planck*Real.log 2 ≤ faceArea) :
    Real.log (RectangleRecords.observations (fun s : Spin v m n => place D s) track R).card ≤
      (AreaSimulation.boundary R).card*faceArea/(4*planck) := by
  apply RectangleRecords.entropy _ _ _ hp
  rw [show Fintype.card Track=112 by decide]
  norm_num
  linarith

end PhysicalPnp.IsingLayout

namespace PhysicalPnp.IsingGaugeLayout

theorem regional_entropy (D : PlanarSpinGrid.Problem v m) (n : ℕ) (R : Finset AreaSimulation.Point)
    {planck faceArea : ℝ} (hp : 0<planck) (scale : 230*planck*Real.log 2 ≤ faceArea) :
    Real.log (RectangleRecords.observations (fun s : Spin v m n => place D s) track R).card ≤
      (AreaSimulation.boundary R).card*faceArea/(4*planck) := by
  apply RectangleRecords.entropy _ _ _ hp
  rw [show Fintype.card Track=115 by decide]
  norm_num
  linarith

end PhysicalPnp.IsingGaugeLayout
