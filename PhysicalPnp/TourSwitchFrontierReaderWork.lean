import PhysicalPnp.TourSwitchFrontierReader
import PhysicalPnp.TourSwitchFrontierWork
import PhysicalPnp.TourSwitchBasisWork
import PhysicalPnp.TourSwitchRawBranchWork

/-! End-to-end indexed work for an unframed adjacency file. The ledger pays
for finding its square side, parse and orbit directory, grouping, materializing
both local matrices, the reachable-vector basis search, restoring numeric
destinations, and the independent full-file/table verifier. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchParse (Board Directory parse prepare)
open TourSwitchBasis (Meter)
open TourSwitchRawBranch (destinations verify sideAllowance)
open TourSwitchWord (side)
variable {n : ℕ} {B : Board (n+1)}

theorem group_volume (D : Directory B) (order : List (Fin (n+1))) :
    volume (groups D order)≤order.length*(n+2) := by
  induction order with
  | nil => simp [groups,volume]
  | cons r rs ih =>
    change (rootGroup D r).rows.length+1+volume (groups D rs)≤_
    simp only [List.length_cons,Nat.succ_mul]
    have one:=rootGroup_size D r
    omega

private theorem assembly_mono {a b s t h k : ℕ} (d : ℕ) (ha : a≤b) (hs : s≤t) (hh : h≤k) :
    assemblyBound a s h d≤assemblyBound b t k d := by
  unfold assemblyBound widthBudget stageBudget tableBudget layoutBudget regionAllowance
  gcongr

/-- For each root, inspect every original source, and read both destinations
from the parsed two-port matching. Recovery scans the order to locate each
source's root and then indexes its flag in the materialized Boolean array. -/
def groupCost (v s : ℕ) := 100*(v+1)*(s+1)+16*(v+1)

def boardBudget (v d : ℕ) :=
  assemblyBound v v (v*(v+1)) d + 140*(d+1)^3*(v+1) + groupCost v v + 4*(d+1)+8

def boardReport (D : Directory B) (order : List (Fin (n+1))) : Meter (Option (List ℕ)) :=
  let gs:=groups D order
  let matrices:=assemble gs
  let one:=unit (dimension gs)
  let search:=TourSwitchBasis.report one matrices.value one
  let result:=search.value.map (fun flags=>destinations (recover D order flags))
  ⟨result,matrices.work+search.work+groupCost (n+1) order.length+4*(dimension gs+1)+8⟩

theorem boardReport_value (D : Directory B) (order : List (Fin (n+1))) :
    (boardReport D order).value=(boardSolve D order).map destinations := by
  unfold boardReport boardSolve TourSwitchBasis.solve
  simp [Option.map_map,Function.comp_def]

theorem boardReport_work (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots) :
    (boardReport D order).work ≤ boardBudget (n+1) (dimension (groups D order)) := by
  let gs:=groups D order
  have num : gs.length≤n+1 := groups_size D order ord
  have ordLen : order.length≤n+1 := by simpa [gs,groups] using num
  have mass : volume gs≤(n+1)*(n+2) := (group_volume D order).trans (Nat.mul_le_mul_right _ ordLen)
  have asm:=(assembly_work gs).trans (assembly_mono (dimension gs) (Nat.le_succ n) num mass)
  have search:=TourSwitchBasis.work (unit _) (assemble gs).value (unit _)
  rw [assemble_value,layers,layersFrom_length] at search
  have price:=search.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right num 1))
  have grouping : groupCost (n+1) order.length≤groupCost (n+1) (n+1) := by unfold groupCost; gcongr
  change (assemble gs).work+(TourSwitchBasis.report _ (assemble gs).value _).work+
    groupCost (n+1) order.length+4*(dimension gs+1)+8≤_
  rw [assemble_value,layers] at ⊢
  unfold boardBudget
  change _≤assemblyBound (n+1) (n+1) ((n+1)*(n+2)) (dimension gs) +
    140*(dimension gs+1)^3*(n+1+1)+groupCost (n+1) (n+1)+4*(dimension gs+1)+8
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add asm price) grouping) _) _

def hintLength (hint : Option (List ℕ)) := (hint.map List.length).getD 0

/-- A fresh directory is computed separately from the matching parser's
factor lists. A numeric reordering is validated only after its length matches
the recovered root count. Invalid hints use the ordinary recovered order. -/
def orderCost (v h : ℕ) := TourSwitchParse.orbitAllowance v+12*(h+1)+32*(v+1)^2+8

def atReport (hint : Option (List ℕ)) : ℕ→Word→Meter (Option (List ℕ))
  | 0,_=>⟨none,1⟩
  | n+1,w=>
    let prep:=prepare (n+1) w
    match prep.value with
    | none=>⟨none,prep.steps+1⟩
    | some data=>
      let D:=data.board.directory
      let body:=boardReport D (orderFor D hint)
      ⟨body.value,prep.steps+orderCost (n+1) (hintLength hint)+body.work+2⟩

theorem atReport_value (hint : Option (List ℕ)) (v : ℕ) (w : Word) :
    (atReport hint v w).value=atSize hint v w := by
  cases v with
  | zero=>rfl
  | succ n=>
    unfold atReport atSize
    dsimp only
    rw [TourSwitchParse.prepare_value]
    cases parse (n+1) w with
    | none=>rfl
    | some B=>exact boardReport_value B.directory _

def dimensionAt (hint : Option (List ℕ)) : ℕ→Word→ℕ
  | 0,_=>1
  | n+1,w=>((parse (n+1) w).map (fun B=>
    let D:=B.directory
    dimension (groups D (orderFor D hint)))).getD 1

def atBudget (len v d h : ℕ) :=
  4*len+6+500*(v+1)^3+orderCost v h+boardBudget v d+3

theorem atReport_work (hint : Option (List ℕ)) (v : ℕ) (w : Word) :
    (atReport hint v w).work≤atBudget w.length v (dimensionAt hint v w) (hintLength hint) := by
  cases v with
  | zero=>
    change 1≤_
    unfold atBudget; omega
  | succ n=>
    have prep:=TourSwitchParse.prepare_steps (n+1) w
    cases found : parse (n+1) w with
    | none=>
      have miss : (prepare (n+1) w).value=none := by rw [TourSwitchParse.prepare_value,found]; rfl
      simp only [atReport,miss,dimensionAt,found,Option.map_none,Option.getD_none]
      unfold atBudget
      omega
    | some B=>
      have hit : (prepare (n+1) w).value=some (TourSwitchParse.schedule B) := by
        rw [TourSwitchParse.prepare_value,found]; rfl
      let D:=B.directory
      let ord:=orderFor D hint
      have body:=boardReport_work D ord (orderFor_perm _ hint)
      simp only [atReport,hit,dimensionAt,found,Option.map_some,Option.getD_some]
      change (prepare (n+1) w).steps+orderCost (n+1) (hintLength hint)+(boardReport D ord).work+2≤
        atBudget _ _ (dimension (groups D ord)) _
      unfold atBudget
      omega

/-- Verification performs another square search and file loading, a square
census, two-index injection checks, and at most v walks of at most v ticks.
On the success path the returned destination list has precisely v records. -/
def verifyCost (len v : ℕ) := sideAllowance len+8*(len+1)+256*(v+1)^3

def reportWith (hint : Option (List ℕ)) (w : Word) : Meter (Option (List ℕ)) :=
  let len:=w.length
  let v:=side len
  let ans:=atReport hint v w
  ⟨ans.value.filter (verify w),sideAllowance len+ans.work+verifyCost len v+3⟩

def report (w : Word) := reportWith none w

theorem reportWith_value (hint : Option (List ℕ)) (w : Word) : (reportWith hint w).value=solveWith hint w := by
  unfold reportWith solveWith candidate
  dsimp only
  rw [atReport_value]

theorem report_value (w : Word) : (report w).value=solve w := reportWith_value none w

def rawBound (len d h : ℕ) :=
  sideAllowance len+atBudget len len d h+verifyCost len len+3

private theorem atBudget_mono {v t : ℕ} (hv : v≤t) (len d h : ℕ) : atBudget len v d h≤atBudget len t d h := by
  unfold atBudget boardBudget orderCost TourSwitchParse.orbitAllowance groupCost
  gcongr
  apply assembly_mono <;> gcongr

theorem reportWith_work (hint : Option (List ℕ)) (w : Word) :
    (reportWith hint w).work ≤ rawBound w.length (dimensionAt hint (side w.length) w) (hintLength hint) := by
  let v:=side w.length
  have small : v≤w.length:=TourSwitchWord.side_le _
  have body:=(atReport_work hint v w).trans (atBudget_mono small _ _ _)
  have chk : verifyCost w.length v≤verifyCost w.length w.length := by unfold verifyCost; gcongr
  change sideAllowance _+(atReport hint v w).work+verifyCost w.length v+3≤_
  unfold rawBound
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left body _) chk) 3

/-- A polynomial in raw length and the actual chosen frontier dimension.
Every table, search history and final independent verification is charged. -/
theorem report_work (w : Word) :
    (report w).work≤rawBound w.length (dimensionAt none (side w.length) w) 0 := reportWith_work none w

/-- Report the chosen bag width, taking zero on parse failure. This
diagnostic is separate from the execution of the solver. -/
def widthAt (hint : Option (List ℕ)) : ℕ→Word→ℕ
  | 0,_=>0
  | n+1,w=>((parse (n+1) w).map (fun B=>
    let D:=B.directory
    width (groups D (orderFor D hint)))).getD 0

theorem dimensionAt_pow (hint : Option (List ℕ)) (v : ℕ) (w : Word) :
    dimensionAt hint v w=2^widthAt hint v w := by
  cases v with
  | zero=>rfl
  | succ n=>cases h:parse (n+1) w <;> simp [dimensionAt,widthAt,dimension,h]

theorem widthAt_chosen (w : Word) (found : parse (n+1) w=some B) (order : List (Fin (n+1)))
    (ord : order.Perm B.directory.roots) :
    widthAt (some (order.map Fin.val)) (side w.length) w=width (groups B.directory order) := by
  have pair:=(TourSwitchParse.parse_isSome (n+1) w).mp (Option.isSome_iff_exists.mpr ⟨B,found⟩)
  have h : side w.length=n+1 := pair.1 ▸ TourSwitchWord.side_square _
  simp [h,widthAt,found,orderFor_named _ _ ord]

theorem rawBound_mono_dimension (len h : ℕ) {d e : ℕ} (le : d≤e) :
    rawBound len d h≤rawBound len e h := by
  unfold rawBound atBudget boardBudget assemblyBound stageBudget tableBudget layoutBudget
  gcongr

theorem reportWith_width (hint : Option (List ℕ)) (w : Word) (k : ℕ)
    (narrow : widthAt hint (side w.length) w≤k) :
    (reportWith hint w).work≤rawBound w.length (2^k) (hintLength hint) := by
  apply (reportWith_work hint w).trans (rawBound_mono_dimension _ _ _)
  rw [dimensionAt_pow]
  exact Nat.pow_le_pow_right (by decide) narrow

theorem report_logarithmic (w : Word) (k : ℕ)
    (narrow : widthAt none (side w.length) w≤(w.length+1).log2*k) :
    (report w).work≤rawBound w.length ((w.length+1)^k) 0 := by
  have dim : dimensionAt none (side w.length) w ≤ (w.length+1)^k := calc
    _ = 2^widthAt none (side w.length) w := dimensionAt_pow ..
    _ ≤ 2^((w.length+1).log2*k) := Nat.pow_le_pow_right (by decide) narrow
    _ = (2^(w.length+1).log2)^k := pow_mul _ _ _
    _ ≤ (w.length+1)^k := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero _)) k
  exact (report_work w).trans (rawBound_mono_dimension _ _ dim)

end PhysicalPnp.TourSwitchFrontier
