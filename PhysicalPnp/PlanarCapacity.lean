import PhysicalPnp.AreaSimulation

/-! An arbitrary plane of mutable cells with a finite uniform alphabet obeys
an area cap on joint records in every finite three-dimensional region. -/

namespace PhysicalPnp.PlanarCapacity

open AreaSimulation

abbrev Column := ℤ × ℤ

def column (p : Point) : Column := (p.1,p.2.1)
def vertical (up : Bool) : Normal := (2,up)

private def altitude (up : Bool) (p : Point) : ℤ := if up then p.2.2 else -p.2.2

private theorem column_step (p : Point) (up : Bool) :
    column (neighbor p (vertical up)) = column p := by cases up <;> rfl

private theorem altitude_step (p : Point) (up : Bool) :
    altitude up (neighbor p (vertical up)) = altitude up p + 1 := by
  cases up <;> simp [altitude,neighbor,vertical,add_comm]

/-- Every occupied vertical column has a bottom and a top exposed face,
even when the finite region is disconnected along that column. -/
theorem exposed {R : Finset Point} {c : Column} (mem : c ∈ R.image column) (up : Bool) :
    ∃ f ∈ boundary R, column f.1 = c ∧ f.2 = vertical up := by
  obtain ⟨a,ha,loc⟩ := Finset.mem_image.mp mem
  let fiber := R.filter (fun p => column p = c)
  have start : a ∈ fiber := Finset.mem_filter.mpr ⟨ha,loc⟩
  obtain ⟨p,hp,highest⟩ := fiber.exists_max_image (altitude up) ⟨a,start⟩
  obtain ⟨inside,same⟩ := Finset.mem_filter.mp hp
  have edge : neighbor p (vertical up) ∉ R := by
    intro h
    have inFiber : neighbor p (vertical up) ∈ fiber :=
      Finset.mem_filter.mpr ⟨h,(column_step p up).trans same⟩
    have top := highest _ inFiber
    rw [altitude_step] at top
    omega
  exact ⟨(p,vertical up),by simp [boundary,inside,edge],same,rfl⟩

theorem two_faces (R : Finset Point) : 2*(R.image column).card ≤ (boundary R).card := by
  classical
  choose face inside coord dir using (fun u : (R.image column) × Bool => exposed u.1.property u.2)
  let mark (u : (R.image column) × Bool) : boundary R := ⟨face u,inside u⟩
  have inj : Function.Injective mark := by
    intro x y h
    have eq : face x = face y := congrArg Subtype.val h
    have c := congrArg (fun f : Face => column f.1) eq
    have n := congrArg (fun f : Face => f.2) eq
    change column (face x).1=column (face y).1 at c
    change (face x).2=(face y).2 at n
    rw [coord x,coord y] at c
    rw [dir x,dir y] at n
    have same : x.2 = y.2 := congrArg (fun normal : Normal => normal.2) n
    exact Prod.ext (Subtype.ext c) same
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm] using
    Fintype.card_le_of_injective mark inj

/-- Only cells in the plane z=0 can vary. A record on the projected columns
completely specifies what any region sees. -/
def patch {S : Type*} (R : Finset Point) (data : R.image column → S) (p : R) : Option S :=
  if p.val.2.2=0 then some (data ⟨column p.val,Finset.mem_image_of_mem _ p.property⟩) else none

def records (S : Type*) [Fintype S] [DecidableEq S] (R : Finset Point) :=
  Finset.univ.image (@patch S R)

theorem snapshot (S : Type*) [Fintype S] [DecidableEq S] (R : Finset Point) (data : Column → S) :
    (fun p : R => if p.val.2.2=0 then some (data (column p.val)) else none) ∈ records S R :=
  Finset.mem_image.mpr ⟨fun c => data c.val,Finset.mem_univ _,rfl⟩

theorem record_bound (S : Type*) [Fintype S] [DecidableEq S] (R : Finset Point) :
    (records S R).card ≤ (Fintype.card S)^(R.image column).card := by
  apply (Finset.card_image_le).trans
  simp [Fintype.card_fun]

theorem area_cap (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] (R : Finset Point)
    {planck faceArea : ℝ} (hp : 0<planck) (calibrated : 2*planck*Real.log (Fintype.card S) ≤ faceArea) :
    Real.log (records S R).card ≤ (boundary R).card*faceArea/(4*planck) := by
  have record_pos : 0<(records S R).card := by
    obtain ⟨a⟩ := (inferInstance : Nonempty S)
    exact Finset.card_pos.mpr ⟨_,snapshot S R (fun _ => a)⟩
  have positive : (0:ℝ)<(records S R).card := by exact_mod_cast record_pos
  have pair : (2:ℝ)*(R.image column).card ≤ (boundary R).card := by exact_mod_cast two_faces R
  have lp := Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := S)) : 1 ≤ (Fintype.card S:ℝ))
  have count := Real.log_le_log positive (by exact_mod_cast record_bound S R :
    ((records S R).card:ℝ) ≤ (Fintype.card S:ℝ)^(R.image column).card)
  rw [Real.log_pow] at count
  apply (le_div_iff₀ (by positivity : (0:ℝ)<4*planck)).mpr
  calc
    _ ≤ ((R.image column).card * Real.log (Fintype.card S))*(4*planck) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = (2*(R.image column).card:ℝ)*(2*planck*Real.log (Fintype.card S)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right pair (by positivity)).trans
      (mul_le_mul_of_nonneg_left calibrated (by positivity))

/-- Four Boolean tracks per mutable planar cell admit one fixed calibration,
independent of the number of rows, columns, clauses, or spins. -/
theorem four_tracks (R : Finset Point) {planck faceArea : ℝ} (hp : 0<planck)
    (calibrated : 2*planck*Real.log 16 ≤ faceArea) :
    Real.log (records (Fin 4 → Bool) R).card ≤ (boundary R).card*faceArea/(4*planck) := by
  apply area_cap _ _ hp
  simpa [Fintype.card_fun] using calibrated

end PhysicalPnp.PlanarCapacity
