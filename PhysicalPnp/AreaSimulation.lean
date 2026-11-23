import PhysicalPnp.ConeLoaderComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-! A uniform computation on a cubic lattice with a single mutable axis.
Every finite region, of any shape, has an area budget for all its distinguishable
joint records. Physical area per face is fixed once per finite device. -/

namespace PhysicalPnp.AreaSimulation

abbrev Point := ℤ × ℤ × ℤ
abbrev Normal := Fin 3 × Bool
abbrev Transverse := Bool × Bool
abbrev Face := Point × Normal

def axis (i : ℤ) : Point := (i,0,0)

def neighbor (p : Point) (d : Normal) : Point :=
  let s : ℤ := if d.2 then 1 else -1
  if d.1=0 then (p.1+s,p.2) else if d.1=1 then (p.1,p.2.1+s,p.2.2) else (p.1,p.2.1,p.2.2+s)

/-- The base cell belongs to the region and its neighbor in the indicated
direction lies outside it. Each exposed square is counted once. -/
def boundary (R : Finset Point) : Finset Face :=
  (R ×ˢ Finset.univ).filter (fun f => neighbor f.1 f.2 ∉ R)

def indices (R : Finset Point) : Finset ℤ :=
  (R.image Prod.fst).filter (fun i => axis i ∈ R)

theorem mem_indices {R : Finset Point} {i : ℤ} : i ∈ indices R ↔ axis i ∈ R := by
  rw [indices, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_image_of_mem Prod.fst h,h⟩⟩

def normal (d : Transverse) : Normal := (if d.1 then 2 else 1,d.2)

private theorem normal_injective : Function.Injective normal := by decide

private def fiber (d : Transverse) (p : Point) : ℤ × ℤ := (p.1, if d.1 then p.2.1 else p.2.2)

private def height (d : Transverse) (p : Point) : ℤ :=
  let k := if d.1 then p.2.2 else p.2.1
  if d.2 then k else -k

private theorem fiber_step (d : Transverse) (p : Point) : fiber d (neighbor p (normal d)) = fiber d p := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem height_step (d : Transverse) (p : Point) :
    height d (neighbor p (normal d)) = height d p + 1 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> simp [normal, neighbor, height, add_comm]

/-- Choose the last region cell along a specified outward transverse ray.
It can be separated from the axis by gaps in the region. -/
theorem ray_face {R : Finset Point} {i : ℤ} (hi : axis i ∈ R) (d : Transverse) :
    ∃ f ∈ boundary R, f.1.1=i ∧ f.2=normal d := by
  let line := R.filter (fun p => fiber d p = (i,0) ∧ 0 ≤ height d p)
  have start : axis i ∈ line := by
    apply Finset.mem_filter.mpr
    refine ⟨hi,?_⟩
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;> simp [fiber,height,axis]
  obtain ⟨p, hp, far⟩ := line.exists_max_image (height d) ⟨_,start⟩
  obtain ⟨inside, coords, forward⟩ := Finset.mem_filter.mp hp
  have edge : neighbor p (normal d) ∉ R := by
    intro next
    have hnext : neighbor p (normal d) ∈ line := by
      apply Finset.mem_filter.mpr
      exact ⟨next, (fiber_step ..).trans coords, by rw [height_step]; omega⟩
    have bound := far _ hnext
    rw [height_step] at bound
    omega
  exact ⟨(p,normal d), by simp [boundary,inside,edge], congrArg Prod.fst coords, rfl⟩

/-- The four transverse rays per axis site give distinct oriented boundary faces. -/
theorem four_faces (R : Finset Point) : 4 * (indices R).card ≤ (boundary R).card := by
  classical
  choose f member position direction using (fun u : (indices R) × Transverse =>
    ray_face (mem_indices.mp u.1.property) u.2)
  let send (u : (indices R) × Transverse) : boundary R := ⟨f u,member u⟩
  have hi : Function.Injective send := by
    intro u v same
    have eq : f u = f v := congrArg Subtype.val same
    have px := congrArg (fun face : Face => face.1.1) eq
    have dr := congrArg Prod.snd eq
    change (f u).1.1 = (f v).1.1 at px
    rw [position u, position v] at px
    rw [direction u, direction v] at dr
    exact Prod.ext (Subtype.ext px) (normal_injective dr)
  simpa [Transverse, Nat.mul_comm] using Fintype.card_le_of_injective send hi

def embed {S : Type} (row : ℤ → S) (p : Point) : Option S :=
  if p.2=(0,0) then some (row p.1) else none

def restrict {S : Type} (R : Finset Point) (row : ℤ → S) : R → Option S := fun p => embed row p

private theorem onAxis {R : Finset Point} (p : R) (h : p.val.2=(0,0)) : p.val.1 ∈ indices R := by
  apply mem_indices.mpr
  have eq : axis p.val.1 = p.val := Prod.ext rfl h.symm
  exact eq ▸ p.property

def patch {S : Type} (R : Finset Point) (data : indices R → S) (p : R) : Option S :=
  if h : p.val.2=(0,0) then some (data ⟨p.val.1,onAxis p h⟩) else none

theorem patch_injective (S : Type) (R : Finset Point) : Function.Injective (@patch S R) := by
  intro a b h
  funext i
  have eq := congrFun h ⟨axis i.val,mem_indices.mp i.property⟩
  simpa [patch,axis] using eq

theorem restrict_eq {S : Type} (R : Finset Point) (row : ℤ → S) :
    restrict R row = patch R (fun i => row i.val) := by
  funext p
  by_cases h : p.val.2=(0,0) <;> simp [restrict, embed, patch, h]

def records (S : Type) [Fintype S] [DecidableEq S] (R : Finset Point) : Finset (R → Option S) :=
  Finset.univ.image (@patch S R)

/-- These are exactly the joint restrictions of all global one-axis records.
The default fills unobserved cells when extending a regional assignment. -/
theorem mem_records {S : Type} [Fintype S] [DecidableEq S] (base : S) (R : Finset Point)
    (v : R → Option S) : v ∈ records S R ↔ ∃ row : ℤ → S, restrict R row = v := by
  constructor
  · intro hv
    obtain ⟨data,_,rfl⟩ := Finset.mem_image.mp hv
    let row (i : ℤ) := if h : i ∈ indices R then data ⟨i,h⟩ else base
    refine ⟨row, ?_⟩
    rw [restrict_eq]
    apply congrArg (patch R)
    funext i
    simp [row,i.property]
  · rintro ⟨row,rfl⟩
    rw [restrict_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem record_count (S : Type) [Fintype S] [DecidableEq S] (R : Finset Point) :
    (records S R).card = (Fintype.card S)^(indices R).card := by
  rw [records, Finset.card_image_of_injective _ (patch_injective S R), Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe]

/-- Face area and Planck area use the same units. Logarithms measure nats. -/
def Budget (q : ℕ) (planck faceArea : ℝ) : Prop := ∀ R : Finset Point,
  Real.log ((q:ℝ)^(indices R).card) ≤ (boundary R).card * faceArea / (4*planck)

theorem area_budget {q : ℕ} (hq : 0<q) {planck faceArea : ℝ} (hp : 0<planck)
    (calibrate : planck*Real.log q ≤ faceArea) : Budget q planck faceArea := by
  intro R
  have geometry : 4*((indices R).card:ℝ) ≤ (boundary R).card := by exact_mod_cast four_faces R
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  rw [Real.log_pow, le_div_iff₀ (by positivity : (0:ℝ)<4*planck)]
  calc
    _ = (4*((indices R).card:ℝ))*(planck*Real.log q) := by ring
    _ ≤ (boundary R).card*(planck*Real.log q) := mul_le_mul_of_nonneg_right geometry (mul_nonneg hp.le hlog)
    _ ≤ _ := mul_le_mul_of_nonneg_left calibrate (by positivity)

theorem records_area (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (R : Finset Point)
    {planck faceArea : ℝ} (hp : 0<planck) (hc : planck*Real.log (Fintype.card S) ≤ faceArea) :
    Real.log (records S R).card ≤ (boundary R).card * faceArea / (4*planck) := by
  rw [record_count, Nat.cast_pow]
  exact area_budget Fintype.card_pos hp hc R

/-- A nonempty one-cell-thick rod from 0 to n. It witnesses the sharp area
coefficient as its length increases. -/
def rod (n : ℕ) := (Finset.Icc (0:ℤ) (n:ℤ)).image axis

private theorem mem_rod {n : ℕ} {p : Point} :
    p ∈ rod n ↔ 0≤p.1 ∧ p.1≤n ∧ p.2=0 := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,rfl⟩
  · rintro ⟨lo,hi,h⟩
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_Icc.mpr ⟨lo,hi⟩,Prod.ext rfl h.symm⟩

private def sideDirs : Finset Normal := Finset.univ.filter (fun d => d.1≠0)

private theorem rod_boundary (n : ℕ) :
    boundary (rod n) = (rod n ×ˢ sideDirs) ∪ {(axis 0,(0,false)),(axis n,(0,true))} := by
  ext f
  rcases f with ⟨⟨i,y,z⟩,j,sign⟩
  fin_cases j <;> cases sign <;> simp [boundary,sideDirs,mem_rod,neighbor,axis,Prod.ext_iff] <;> omega

private theorem interval_size (n : ℕ) : (Finset.Icc (0:ℤ) (n:ℤ)).card = n+1 := by
  rw [Int.card_Icc]
  omega

theorem rod_indices (n : ℕ) : (indices (rod n)).card = n+1 := by
  have h : indices (rod n) = Finset.Icc (0:ℤ) n := by ext i; simp [mem_indices,mem_rod,axis]
  rw [h,interval_size]

theorem rod_faces (n : ℕ) : (boundary (rod n)).card = 4*(n+1)+2 := by
  have dom : (rod n).card=n+1 := by
    rw [rod,Finset.card_image_of_injective _ (show Function.Injective axis from fun _ _ h => congrArg Prod.fst h),
      interval_size]
  have dis : Disjoint (rod n ×ˢ sideDirs) {(axis 0,(0,false)),(axis n,(0,true))} := by
    apply Finset.disjoint_left.mpr
    intro f h1 h2
    rcases Finset.mem_insert.mp h2 with rfl|h2
    · simp [sideDirs] at h1
    · obtain rfl := Finset.mem_singleton.mp h2
      simp [sideDirs] at h1
  rw [rod_boundary, Finset.card_union_of_disjoint dis, Finset.card_product, dom,
    show sideDirs.card=4 by decide, Finset.card_pair (by simp : ((axis 0,(0,false)) : Face) ≠ (axis n,(0,true)))]
  omega

/-- Waiting for arbitrarily long rods makes the calibration necessary as
well as sufficient for this exact family of records and every finite region. -/
theorem budget_iff {q : ℕ} (hq : 0<q) {planck faceArea : ℝ} (hp : 0<planck) :
    Budget q planck faceArea ↔ planck*Real.log q ≤ faceArea := by
  refine ⟨?_, area_budget hq hp⟩
  intro cap
  by_contra! bad
  have pos : 0 < 4*(planck*Real.log q-faceArea) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*faceArea/(4*(planck*Real.log q-faceArea)))
  have beyond := (div_lt_iff₀ pos).mp hn
  have bound := cap (rod n)
  rw [rod_indices,rod_faces,Real.log_pow,le_div_iff₀ (by positivity : (0:ℝ)<4*planck)] at bound
  push_cast at bound
  nlinarith only [beyond,bound,bad]

/-- The same rule acts at every cubic cell. The x-neighbors and center are
all that it reads. A site with an absent input remains absent. -/
def localRule {S : Type} (rule : Rule S) : Rule (Option S)
  | some a, some b, some c => some (rule a b c)
  | _, _, _ => none

def tick {S : Type} (rule : Rule S) (world : Point → Option S) (p : Point) : Option S :=
  localRule rule (world (neighbor p (0,false))) (world p) (world (neighbor p (0,true)))

def evolve3 {S : Type} (rule : Rule S) (world : Point → Option S) : ℕ → Point → Option S
  | 0 => world
  | t+1 => tick rule (evolve3 rule world t)

theorem tick_embed {S : Type} (rule : Rule S) (row : ℤ → S) :
    tick rule (embed row) = embed (tickLine rule row) := by
  funext p
  by_cases h : p.2=0 <;> simp [tick,embed,neighbor,localRule,tickLine,h,sub_eq_add_neg]

theorem evolution {S : Type} (rule : Rule S) (row : ℤ → S) (t : ℕ) :
    evolve3 rule (embed row) t = embed (evolve rule row t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg (tick rule) ih).trans (tick_embed ..)

def project {S : Type} (base : S) (world : Point → Option S) (i : ℤ) := (world (axis i)).getD base

theorem project_embed {S : Type} (base : S) (row : ℤ → S) : project base (embed row) = row := by
  funext i
  simp [project,embed,axis]

theorem project_evolution {S : Type} (base : S) (rule : Rule S) (row : ℤ → S) (t : ℕ) :
    project base (evolve3 rule (embed row) t) = evolve rule row t := by rw [evolution, project_embed]

theorem off_axis_fixed {S : Type} (rule : Rule S) (row : ℤ → S) (t : ℕ) {p : Point}
    (off : p.2≠(0,0)) : evolve3 rule (embed row) t p = none := by
  change p.2 ≠ 0 at off
  simp [evolution,embed,off]

theorem snapshot_mem {S : Type} [Fintype S] [DecidableEq S] (base : S) (rule : Rule S)
    (row : ℤ → S) (t : ℕ) (R : Finset Point) :
    (fun p : R => evolve3 rule (embed row) t p) ∈ records S R := by
  rw [evolution]
  exact (mem_records base R _).mpr ⟨_,rfl⟩

def observe (D : LocalDevice) (row : ℤ → D.State) (t : ℕ) : Bool :=
  D.read (project (D.load false .blank) (evolve3 D.tick (embed row) t) 0)

theorem observation (D : LocalDevice) (row : ℤ → D.State) (t : ℕ) :
    observe D row t = D.read (evolve D.tick row t 0) := by rw [observe,project_evolution]

/-- Each fixed finite device chooses one face area for all inputs, times,
certificates and regions. The Planck area is fixed across devices. -/
def InAreaP (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ) (faceArea : ℝ), 0<faceArea ∧
    Budget (@Fintype.card D.State D.finiteState) planck faceArea ∧
    ∀ x : Word, observe D (D.start x) (p.eval x.length) = L x

def InAreaNP (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (s p : Polynomial ℕ) (faceArea : ℝ), 0<faceArea ∧
    Budget (@Fintype.card D.State D.finiteState) planck faceArea ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length≤s.eval x.length ∧
      observe D (Verification.loadPair D x w) (p.eval x.length) = true

private theorem calibration (D : LocalDevice) {planck : ℝ} (hp : 0<planck) :
    ∃ a : ℝ, 0<a ∧ Budget (@Fintype.card D.State D.finiteState) planck a := by
  letI : Fintype D.State := D.finiteState
  letI : Nonempty D.State := ⟨D.load false .blank⟩
  have hn := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D.State) : 1 ≤ (Fintype.card D.State : ℝ))
  refine ⟨planck*Real.log (Fintype.card D.State)+planck, by positivity, area_budget Fintype.card_pos hp ?_⟩
  exact le_add_of_nonneg_right hp.le

theorem areaP_iff (L : Language) {planck : ℝ} (hp : 0<planck) :
    InAreaP planck L ↔ InP L := by
  rw [← inLocalP_iff_inP]
  constructor
  · rintro ⟨D,p,_,_,_,h⟩
    exact ⟨D,p,fun x => (observation ..).symm.trans (h x)⟩
  · rintro ⟨D,p,h⟩
    obtain ⟨a,pos,cap⟩ := calibration D hp
    exact ⟨D,p,a,pos,cap,fun x => (observation ..).trans (h x)⟩

theorem areaNP_iff (L : Language) {planck : ℝ} (hp : 0<planck) :
    InAreaNP planck L ↔ InNP L := by
  rw [← inLocalNP_iff_inNP]
  constructor
  · rintro ⟨D,s,p,_,_,_,h⟩
    exact ⟨D,s,p,by simpa only [observation] using h⟩
  · rintro ⟨D,s,p,h⟩
    obtain ⟨a,pos,cap⟩ := calibration D hp
    exact ⟨D,s,p,a,pos,cap,by simpa only [observation] using h⟩

theorem equality_iff {planck : ℝ} (hp : 0<planck) :
    PEqualsNP ↔ ∀ L : Language, InAreaP planck L ↔ InAreaNP planck L := by
  simp only [areaP_iff _ hp,areaNP_iff _ hp,PEqualsNP]

end PhysicalPnp.AreaSimulation
