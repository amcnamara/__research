import PhysicalPnp.GroundReadoutDensityClause

/-! A single ferromagnetic bond and two nonnegative unary fields attain the
density bound without auxiliary spins or tests. Free spins with binary tests
give exact approximation controls. -/
namespace PhysicalPnp.GroundReadoutDensity

open SignedCut (Network)
open SignedGroundMedian (energy)
open GroundReadoutMajority (Ground Probe read)
noncomputable section

private theorem identity_read (x : Cube n) : read id (fun _ => false) x = x :=
  funext fun i => Bool.false_xor (x i)

def implicationNetwork (i j : Fin n) : Network (Fin n) (Fin 1) :=
  ⟨fun _ => i, fun _ => j, fun _ => false⟩

def implicationField (i j v : Fin n) (b : Bool) : ℝ :=
  (if v=i then if b then 1 else 0 else 0) + (if v=j then if b then 0 else 1 else 0)

def implication (i j : Fin n) (x : Cube n) : Prop := ¬(x i=true ∧ x j=false)

theorem implication_energy (i j : Fin n) (x : Cube n) :
    energy (implicationNetwork i j) (fun _ => 1) (implicationField i j) x =
      if x i=true ∧ x j=false then 3 else 1 := by
  simp only [energy,implicationField,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    SignedCut.cost,implicationNetwork,IsingSignedPatch.edgeCost,HotChain.mismatch,cond_false]
  cases h : x i <;> cases h' : x j <;> norm_num [h,h']

theorem implication_physical (i j : Fin n) : Physical (implication i j) := by
  let network := implicationNetwork i j
  have floor (x : Cube n) : 1 ≤ energy network (fun _ => 1) (implicationField i j) x := by
    rw [implication_energy]
    split <;> norm_num
  refine ⟨n,1,0,network,fun _ => 1,implicationField i j,1,Fin.elim0,id,fun _ => false,
    fun _ => by norm_num,floor,fun _ => rfl,?_⟩
  intro u
  constructor
  · intro h
    exact ⟨u,⟨(implication_energy i j u).trans (if_neg h),fun k => k.elim0⟩,identity_read u⟩
  · rintro ⟨x,h,eq⟩
    rw [identity_read] at eq
    subst u
    intro bad
    have cost := implication_energy i j x
    rw [if_pos bad] at cost
    have ground := h.1
    change energy (implicationNetwork i j) (fun _ => 1) (implicationField i j) x = 1 at ground
    linarith

theorem implication_count (i j : Fin n) (distinct : i ≠ j) :
    4*(rows (implication i j)).card = 3*2^n := by
  let bad := Function.update (fun _ : Fin n => false) i true
  have spec : implication i j = clause {i,j} bad := by
    funext x
    apply propext
    simp [implication,clause,agrees,bad,distinct.symm]
  have size : ({i,j} : Finset (Fin n)).card = 2 := Finset.card_pair distinct
  have enough : 2 ≤ n := by simpa [size] using Finset.card_le_univ ({i,j} : Finset (Fin n))
  have split : 2^n = 4*2^(n-2) := split_power n 2 enough
  rw [spec,clause_count,size,split]
  omega

theorem sharp (n : ℕ) (two : 2 ≤ n) : ∃ R : Cube n → Prop,
    Physical R ∧ (∃ y, ¬R y) ∧ 4*(rows R).card = 3*2^n := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have distinct : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  refine ⟨implication i j,implication_physical i j,⟨Function.update (fun _ => false) i true,?_⟩,
    implication_count i j distinct⟩
  simp [implication,distinct.symm]

/-- Any conjunction of the specified binary readouts can itself be
implemented by a zero-energy substrate with all spins exposed. -/
theorem free_checks (R : Cube n → Prop) (checks : Fin j → Probe (Fin n))
    (spec : ∀x, R x ↔ ∀ k, (checks k).test x=true) : Physical R := by
  let G : Network (Fin n) (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩
  have flat (x : Cube n) : energy G (fun _ => 0) (fun _ _ => 0) x = 0 := by simp [energy]
  refine ⟨n,0,j,G,fun _ => 0,fun _ _ => 0,0,checks,id,fun _ => false,
    fun k => k.elim0,fun x => (flat x).ge,fun k => k.elim0,?_⟩
  intro u
  constructor
  · intro h
    exact ⟨u,⟨flat u,(spec u).mp h⟩,identity_read u⟩
  · rintro ⟨x,g,h⟩
    rw [identity_read] at h
    exact h ▸ (spec x).mpr g.2

theorem all_physical (n : ℕ) : Physical (fun _ : Cube n => True) :=
  free_checks _ (Fin.elim0 : Fin 0 → Probe (Fin n)) (fun _ => ⟨fun _ j => j.elim0,fun _ => trivial⟩)

/-- Excluding one fixed pattern is the exterior negation of a representable
existential ground readout. A unary pin implements each required coordinate. -/
theorem pins_physical (S : Finset (Fin n)) (bad : Cube n) : Physical (agrees S bad) := by
  let checks (i : Fin n) : Probe (Fin n) :=
    ⟨i,i,fun b _ => if i ∈ S then b == bad i else true⟩
  apply free_checks _ checks
  intro x
  change agrees S bad x ↔ ∀ i : Fin n, (if i ∈ S then x i == bad i else true) = true
  constructor
  · intro h i
    by_cases p : i ∈ S
    · simp [p,h i p]
    · simp [p]
  · intro h i hi
    simpa [hi] using h i

theorem externally_inverted (S : Finset (Fin n)) (bad : Cube n) :
    ∃ R : Cube n → Prop, Physical R ∧ ∀ x, clause S bad x ↔ ¬R x :=
  ⟨agrees S bad,pins_physical S bad,fun _ => Iff.rfl⟩

theorem error_attained (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3)
    (code : Cube n ≃ Cube n) :
    ∃ R : Cube n → Prop, Physical R ∧ uniformError (clause S bad) (encoded R code) = 1/8 := by
  classical
  refine ⟨fun _ => True,all_physical n,?_⟩
  have err : disagreements (clause S bad) (encoded (fun _ => True) code) = rows (agrees S bad) := by
    ext x
    simp [disagreements,clause,encoded]
  have enough : 3 ≤ n := by simpa [three] using Finset.card_le_univ S
  have pow : (2:ℚ)^n = 8*(2:ℚ)^(n-3) := by exact_mod_cast split_power n 3 enough
  rw [uniformError,err,cylinder_card,three,pow]
  push_cast
  field_simp
  ring

theorem pair_physical (i j : Fin n) (bad : Cube n) : Physical (clause {i,j} bad) := by
  let check : Probe (Fin n) := ⟨i,j,fun a b => decide (a ≠ bad i ∨ b ≠ bad j)⟩
  apply free_checks _ (fun _ : Fin 1 => check)
  intro x
  simp [GroundReadoutMajority.Probe.test,check,clause,agrees]
  tauto

/-- Requiring at least one of two selected literals to be true attains the
same error solely through false negatives. Its readout is a single binary test. -/
theorem sound_approximation (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3) :
    ∃ R : Cube n → Prop, Physical R ∧ (∀x, R x → clause S bad x) ∧
      uniformError (clause S bad) R = 1/8 := by
  classical
  obtain ⟨A,sub,size⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
  have physical : Physical (clause A bad) := by
    obtain ⟨i,j,_,eq⟩ := Finset.card_eq_two.mp size
    rw [eq]
    exact pair_physical i j bad
  have sound (x : Cube n) (h : clause A bad x) : clause S bad x :=
    fun all => h (fun i hi => all i (sub hi))
  refine ⟨clause A bad,physical,sound,?_⟩
  have accepted : rows (clause A bad) ⊆ rows (clause S bad) :=
    fun x hx => (mem_rows ..).mpr (sound x ((mem_rows ..).mp hx))
  have miss : disagreements (clause S bad) (clause A bad) =
      rows (clause S bad) \ rows (clause A bad) := by
    ext x
    simp only [disagreements,mem_rows,Finset.mem_sdiff]
    have h := sound x
    tauto
  have enough : 3 ≤ n := by simpa [three] using Finset.card_le_univ S
  have eight : 2^n = 8*2^(n-3) := split_power n 3 enough
  have twice : 2^(n-2) = 2*2^(n-3) := by
    conv_lhs => rw [show n-2 = 1+(n-3) by omega,pow_add]
    simp
  have exact : (disagreements (clause S bad) (clause A bad)).card = 2^(n-3) := by
    rw [miss,Finset.card_sdiff accepted,ternary_count S bad three,clause_count,size,eight,twice]
    omega
  have pow : (2:ℚ)^n = 8*(2:ℚ)^(n-3) := by exact_mod_cast eight
  rw [uniformError,exact,pow]
  push_cast
  field_simp
  ring

theorem record_error_rate (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : Cube n) (R : Cube n → Prop) (physical : Physical R) (code : Cube n ≃ Cube n) :
    1/8 ≤ uniformError (fun x => (ternaryRecord i j k bad).eval x = true) (encoded R code) := by
  have eq : (fun x => (ternaryRecord i j k bad).eval x = true) = clause {i,j,k} bad :=
    funext (fun x => propext (record_eval i j k bad x))
  rw [eq]
  apply ternary_error_rate _ _ _ R physical code
  simp [Finset.card_insert_of_not_mem,ij,ik,jk]

end
end PhysicalPnp.GroundReadoutDensity
