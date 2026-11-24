import PhysicalPnp.TourSwitchFrontierReaderWork

/-! Measure both exponents from one public square-matrix parse. The long
switch list is already part of the extracted schedule. Measuring the
frontier uses sets of vertex names and their cardinalities. None of the
color-subset dictionaries or transition matrices are constructed here. -/
namespace PhysicalPnp.TourSwitchHybrid
open TourSwitchParse (Board Directory Schedule parse schedule prepare)
open TourSwitchBasis (Meter)
open TourSwitchWord (side)
open TourSwitchFrontier (width groups orderFor orderFor_perm orderCost groupCost widthBudget volume hintLength
  groups_size group_volume regionAllowance)

structure Profile where
  long : ℕ
  frontier : ℕ
  deriving Repr, DecidableEq

def Profile.useFrontier (p : Profile) : Bool := decide (p.frontier≤p.long)
def Profile.exponent (p : Profile) := min p.long p.frontier
def exponent (p : Option Profile) := (p.map Profile.exponent).getD 0

structure Plan (n : ℕ) where
  data : Schedule (n+1)
  directory : Directory data.board
  order : List (Fin (n+1))
  ordered : order.Perm directory.roots
  profile : Profile
  long_eq : profile.long=data.large.length
  width_eq : profile.frontier=width (groups directory order)

def plan (hint : Option (List ℕ)) (data : Schedule (n+1)) : Meter (Plan n) :=
  let D:=data.board.directory
  let order:=orderFor D hint
  let gs:=groups D order
  let p:=Profile.mk data.large.length (width gs)
  let setup:=orderCost (n+1) (hintLength hint)+groupCost (n+1) order.length+
    widthBudget n (volume gs)+data.large.length+data.small.length+8
  ⟨⟨data,D,order,orderFor_perm _ _,p,rfl,rfl⟩,setup⟩

theorem plan_profile (hint : Option (List ℕ)) (B : Board (n+1)) :
    (plan hint (schedule B)).value.profile=
      ⟨B.large.length,width (groups B.directory (orderFor B.directory hint))⟩ := rfl

def setupBound (v h : ℕ) :=
  orderCost v h+groupCost v v+widthBudget v (v*(v+1))+v+v+8

theorem plan_work (hint : Option (List ℕ)) (B : Board (n+1)) :
    (plan hint (schedule B)).work≤setupBound (n+1) (hintLength hint) := by
  let D:=B.directory
  let ord:=orderFor D hint
  let gs:=groups D ord
  have ordLen : ord.length≤n+1 := by simpa [groups] using groups_size D ord (orderFor_perm _ _)
  have vol : volume gs≤(n+1)*(n+2) := (group_volume D ord).trans (Nat.mul_le_mul_right _ ordLen)
  have dir:=TourSwitchParse.width_bound B
  have big : B.large.length≤n+1 := by omega
  have small : B.small.length≤n+1 := by omega
  change orderCost _ _+groupCost (n+1) ord.length+widthBudget n (volume gs)+B.large.length+B.small.length+8≤_
  unfold setupBound widthBudget regionAllowance groupCost
  gcongr
  exact Nat.le_succ n

def load (hint : Option (List ℕ)) (n : ℕ) (w : Word) : Meter (Option (Plan n)) :=
  let raw:=prepare (n+1) w
  match raw.value with
  | none=>⟨none,raw.steps+1⟩
  | some data=>
    let out:=plan hint data
    ⟨some out.value,raw.steps+out.work+2⟩

theorem load_value (hint : Option (List ℕ)) (n : ℕ) (w : Word) :
    (load hint n w).value=(parse (n+1) w).map (fun B=>(plan hint (schedule B)).value) := by
  unfold load
  dsimp only
  rw [TourSwitchParse.prepare_value]
  cases parse (n+1) w <;> rfl

def loadBound (len v h : ℕ) := 4*len+6+500*(v+1)^3+setupBound v h+2

theorem load_work (hint : Option (List ℕ)) (n : ℕ) (w : Word) :
    (load hint n w).work≤loadBound w.length (n+1) (hintLength hint) := by
  have prep:=TourSwitchParse.prepare_steps (n+1) w
  cases found:parse (n+1) w with
  | none=>
    have miss : (prepare (n+1) w).value=none := by rw [TourSwitchParse.prepare_value,found]; rfl
    simp only [load,miss,loadBound]
    omega
  | some B=>
    have hit : (prepare (n+1) w).value=some (schedule B) := by rw [TourSwitchParse.prepare_value,found]; rfl
    simp only [load,hit,loadBound]
    exact Nat.add_le_add_right (Nat.add_le_add prep (plan_work _ B)) _

def measureAt (hint : Option (List ℕ)) : ℕ→Word→Meter (Option Profile)
  | 0,_=>⟨none,1⟩
  | n+1,w=>
    let result:=load hint n w
    ⟨result.value.map Plan.profile,result.work+2⟩

def measureWith (hint : Option (List ℕ)) (w : Word) : Meter (Option Profile) :=
  let p:=measureAt hint (side w.length) w
  ⟨p.value,TourSwitchRawBranch.sideAllowance w.length+p.work+2⟩

def measure (w : Word) := measureWith none w

theorem measure_parsed (hint : Option (List ℕ)) (w : Word) (B : Board (n+1))
    (parsed : parse (n+1) w=some B) :
    (measureWith hint w).value=some ⟨B.large.length,width (groups B.directory (orderFor B.directory hint))⟩ := by
  have shape:=(TourSwitchParse.parse_isSome (n+1) w).mp (Option.isSome_iff_exists.mpr ⟨B,parsed⟩)
  have d : side w.length=n+1 := shape.1 ▸ TourSwitchWord.side_square _
  simp [measureWith,d,measureAt,load_value,parsed,plan_profile]

theorem loadBound_mono {v t : ℕ} (le : v≤t) (len h : ℕ) : loadBound len v h≤loadBound len t h := by
  unfold loadBound setupBound orderCost groupCost widthBudget regionAllowance TourSwitchParse.orbitAllowance
  gcongr

def measureBound (len h : ℕ) := TourSwitchRawBranch.sideAllowance len+loadBound len len h+4

theorem measure_work (hint : Option (List ℕ)) (w : Word) :
    (measureWith hint w).work≤measureBound w.length (hintLength hint) := by
  have le:=TourSwitchWord.side_le w.length
  unfold measureWith measureBound
  dsimp only
  cases h:side w.length with
  | zero=>simp only [measureAt]; unfold loadBound; omega
  | succ n=>
    have small : n+1≤w.length := h ▸ le
    have first:=(load_work hint n w).trans (loadBound_mono small _ _)
    simp only [measureAt]
    omega

end PhysicalPnp.TourSwitchHybrid
