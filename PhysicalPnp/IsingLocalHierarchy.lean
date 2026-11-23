import PhysicalPnp.IsingSpatialWitness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! An explicit hierarchy of local spin tables, with full second-moment
positivity at every level. The entry bound applies when each assignment in
a context has its own address, including assignments of equal probability. -/

namespace PhysicalPnp.IsingLocalHierarchy

set_option synthInstance.maxSize 512

abbrev Table (X : Type*) := Finset X → Finset X → ℚ

section Local

variable {X : Type*} [DecidableEq X]

def agree (p : Table X) (u v : X) := p {u,v} ∅ + p ∅ {u,v}

/-- The matrix entries are expectations of products of signs in {−1,+1}. -/
def moment (p : Table X) (u v : X) : ℝ := ((2*agree p u v-1 : ℚ) : ℝ)

/-- `p A B` prescribes ones on `A` and zeros on `B`. Only entries of order
at most `max 2 k` participate. Order two supplies the bond objective and
the full matrix, including at the two smallest values of `k`. -/
structure Feasible [Fintype X] (k : ℕ) (p : Table X) : Prop where
  normalized : p ∅ ∅=1
  nonnegative : ∀ A B, (A∪B).card ≤ max 2 k → 0≤p A B
  conflict : ∀ A B, (A∪B).card ≤ max 2 k → ¬ Disjoint A B → p A B=0
  restrict : ∀ A B u, (insert u (A∪B)).card ≤ max 2 k →
    p (insert u A) B + p A (insert u B)=p A B
  fair : ∀ u, p {u} ∅=1/2 ∧ p ∅ {u}=1/2
  positive : ∀ c : X→ℝ, 0≤∑ u,∑ v,c u*moment p u v*c v

end Local

abbrev Vertex (m : ℕ) := IsingPatchLayout.Spin (2*m+1)
abbrev Edge (m : ℕ) := IsingPatchLayout.Bond (2*m+1)

def localTable (m : ℕ) : Table (Vertex m) := IsingMarginalGrid.pattern m IsingSpatialWitness.label

theorem moment_eq {m : ℕ} (hm : 0<m) (u v : Vertex m) : moment (localTable m) u v=
    IsingCovariance.covariance m (IsingSpatialWitness.label u) (IsingSpatialWitness.label v) := by
  change ((2*IsingMarginalGrid.agreement m _ u v-1 : ℚ) : ℝ)=_
  rw [IsingMarginalGrid.agreement_eq hm]
  by_cases eq : IsingSpatialWitness.label u=IsingSpatialWitness.label v <;>
    norm_num [IsingCovariance.covariance,eq]

theorem feasible {m k : ℕ} (hm : 0<m) (hk : k≤2*m) : Feasible k (localTable m) := by
  let ρ : Vertex m → Fin (2*m+1) := IsingSpatialWitness.label
  have fits : max 2 k≤2*m := max_le (by omega) hk
  constructor
  · exact IsingSpatialWitness.normalized m [] (by simp)
  · intro A B _
    exact IsingMarginalGrid.pattern_nonneg hm _ A B
  · intro A B _ conflict
    obtain ⟨v,ha,hb⟩ := Finset.not_disjoint_iff.mp conflict
    have overlap : ¬ Disjoint (A.image ρ) (B.image ρ) := fun h =>
      Finset.disjoint_left.mp h (Finset.mem_image_of_mem ρ ha) (Finset.mem_image_of_mem ρ hb)
    change (if Disjoint (A.image ρ) (B.image ρ) then _ else 0)=0
    exact if_neg overlap
  · intro A B u room
    let S := insert u (A∪B)
    have a : A⊆S := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
    have b : B⊆S := Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
    exact IsingMarginalGrid.restrict m ρ (S.image ρ) (Finset.card_image_le.trans (room.trans fits))
      [u] A B (Finset.image_subset_image a) (Finset.image_subset_image b)
      (by intro v hv; simp only [List.mem_singleton] at hv; subst v; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  · intro u
    constructor
    · change (if Disjoint (({u}:Finset (Vertex m)).image ρ) ((∅:Finset (Vertex m)).image ρ) then
        IsingCovariance.table m (({u}:Finset (Vertex m)).image ρ).card ((∅:Finset (Vertex m)).image ρ).card else 0)=1/2
      simpa using (IsingCovariance.fair_site hm).1
    · change (if Disjoint ((∅:Finset (Vertex m)).image ρ) (({u}:Finset (Vertex m)).image ρ) then
        IsingCovariance.table m ((∅:Finset (Vertex m)).image ρ).card (({u}:Finset (Vertex m)).image ρ).card else 0)=1/2
      simpa using (IsingCovariance.fair_site hm).2
  · intro c
    simp_rw [moment_eq hm]
    exact IsingSpatialWitness.covariance hm c

def objective (p : Table (Vertex m)) : ℚ := ∑ b : Edge m,
  if IsingPatchLayout.negative b then agree p (IsingPatchLayout.ends b).1 (IsingPatchLayout.ends b).2
  else 1-agree p (IsingPatchLayout.ends b).1 (IsingPatchLayout.ends b).2

def target (m : ℕ) : ℚ := 4*(m:ℚ)^2-1

theorem value {m : ℕ} (hm : 0<m) : objective (localTable m)=target m :=
  IsingSpatialWitness.pseudo_energy hm

theorem gap {m k : ℕ} (hm : 0<m) (hk : k≤2*m) :
    (∃ p : Table (Vertex m), Feasible k p ∧ objective p=target m) ∧
    (∀ s : IsingPatchLayout.State (2*m+1), 4*m^2≤IsingSpatialWitness.energy s) ∧
    ∃ s : IsingPatchLayout.State (2*m+1), IsingSpatialWitness.energy s=4*m^2 :=
  ⟨⟨localTable m,feasible hm hk,value hm⟩,IsingSpatialWitness.minimum m⟩

def Excludes (m k : ℕ) := ¬ ∃ p : Table (Vertex m), Feasible k p ∧ objective p≤target m

theorem required_order {m k : ℕ} (hm : 0<m) (reject : Excludes m k) : 2*m+1≤k := by
  by_contra! small
  exact reject ⟨localTable m,feasible hm (by omega),(value hm).le⟩

/-- Addresses need only be distinct within a single context. The interface
permits sharing between contexts and imposes no bit width on their values. -/
def Materializes (X : Type*) (k cells : ℕ) := ∀ S : Finset X, S.card≤max 2 k →
  Nonempty ((S → Bool) ↪ Fin cells)

def representative (i : Fin (2*m+1)) : Vertex m := .inl (i,0,0)

private theorem representatives_injective (m : ℕ) : Function.Injective (@representative m) :=
  fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

theorem required_entries {m k cells : ℕ} (hm : 0<m) (reject : Excludes m k)
    (full : Materializes (Vertex m) k cells) : 2^(2*m+1)≤cells := by
  let S : Finset (Vertex m) := Finset.univ.image representative
  have count : S.card=2*m+1 := by
    simp [S,Finset.card_image_of_injective _ (representatives_injective m)]
  obtain ⟨slot⟩ := full S (count.le.trans ((required_order hm reject).trans (le_max_right _ _)))
  simpa [count] using Fintype.card_le_of_injective slot slot.injective

private theorem pow_dominates (C d : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, C*n^d < 2^n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d (r:=2) (by norm_num)
  have small := lim.eventually (Iio_mem_nhds (show (0:ℝ)<1/((C:ℝ)+1) by positivity))
  filter_upwards [small] with n hn
  change (n:ℝ)^d/(2:ℝ)^n < 1/((C:ℝ)+1) at hn
  have cross := (div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^n) (by positivity : 0<(C:ℝ)+1)).mp hn
  have bound : (C:ℝ)*(n:ℝ)^d < (2:ℝ)^n := by nlinarith [show 0≤(n:ℝ)^d by positivity]
  exact_mod_cast bound

/-- For any fixed polynomial growth budget in the physical rectangle's area,
all sufficiently large members exceed that budget whenever the interface
materializes its contexts and the relaxation actually excludes the target. -/
theorem exceeds_area_budget (C d : ℕ) : ∃ threshold : ℕ, ∀ m≥threshold, ∀ k cells,
    Excludes m k → Materializes (Vertex m) k cells →
    C*(Fintype.card (IsingPatchLayout.Rectangle (2*m+1)))^d < cells := by
  obtain ⟨n₀,large⟩ := Filter.eventually_atTop.mp (pow_dominates (C*45^d) (4*d))
  refine ⟨n₀+1,?_⟩
  intro m hm k cells reject full
  let N := 2*m+1
  have area := IsingSpatialWitness.area_bound N (by dsimp [N]; omega)
  calc C*Fintype.card (IsingPatchLayout.Rectangle N)^d ≤ C*(45*N^4)^d :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left area _)
       _ = (C*45^d)*N^(4*d) := by rw [mul_pow,pow_mul,mul_assoc]
       _ < 2^N := large N (by dsimp [N]; omega)
       _ ≤ cells := required_entries (by omega) reject full

section Full

variable {X : Type*} [Fintype X] [DecidableEq X] {p : Table X} {k : ℕ}

private theorem expand (f : Feasible k p) (full : Fintype.card X≤k) (A B U : Finset X) :
    ∑ H∈U.powerset, p (A∪H) (B∪(U\H))=p A B := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U fresh old =>
    rw [Finset.sum_powerset_insert fresh,← Finset.sum_add_distrib,←old]
    apply Finset.sum_congr rfl
    intro H hH
    have absent : i∉H := fun h => fresh ((Finset.mem_powerset.mp hH) h)
    rw [Finset.insert_sdiff_of_not_mem _ absent,Finset.insert_sdiff_insert,Finset.sdiff_insert_of_not_mem fresh,
      Finset.union_insert,Finset.union_insert,add_comm]
    exact f.restrict _ _ _ ((Finset.card_le_univ _).trans (full.trans (le_max_right _ _)))

/-- `H` is the set of spins equal to one in a complete assignment. -/
def weight (p : Table X) (H : Finset X) := p H Hᶜ

/-- At a full level, one common distribution recovers every cylinder. -/
theorem full_cylinders (f : Feasible k p) (full : Fintype.card X≤k) (A B : Finset X) :
    p A B=∑ H : Finset X, if A⊆H ∧ B⊆Hᶜ then weight p H else 0 := by
  rw [← expand f full A B Finset.univ,Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro H _
  change p (A∪H) (B∪Hᶜ)=_
  by_cases ok : A⊆H ∧ B⊆Hᶜ
  · simp [ok,Finset.union_eq_right.mpr ok.1,Finset.union_eq_right.mpr ok.2,weight]
  · rw [if_neg ok]
    apply f.conflict _ _ ((Finset.card_le_univ _).trans (full.trans (le_max_right _ _)))
    intro dis
    apply ok
    constructor
    · intro u hu
      by_contra no
      exact Finset.disjoint_left.mp dis (Finset.mem_union_left _ hu)
        (Finset.mem_union_right _ (Finset.mem_compl.mpr no))
    · intro u hu
      apply Finset.mem_compl.mpr
      intro yes
      exact Finset.disjoint_left.mp dis (Finset.mem_union_right _ yes) (Finset.mem_union_left _ hu)

theorem full_law (f : Feasible k p) (full : Fintype.card X≤k) :
    (∀ H, 0≤weight p H) ∧ (∑ H,weight p H)=1 := by
  refine ⟨fun H => f.nonnegative _ _ ((Finset.card_le_univ _).trans (full.trans (le_max_right _ _))),?_⟩
  simpa [f.normalized] using (full_cylinders f full ∅ ∅).symm

private theorem full_agreement (f : Feasible k p) (full : Fintype.card X≤k) (u v : X) :
    agree p u v=∑ H : Finset X, if (u∈H ↔ v∈H) then weight p H else 0 := by
  rw [agree,full_cylinders f full {u,v} ∅,full_cylinders f full ∅ {u,v},← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases a : u∈H <;> by_cases b : v∈H <;> simp [Finset.insert_subset_iff,a,b]

end Full

def stateOf (H : Finset (Vertex m)) : IsingPatchLayout.State (2*m+1) := fun i => decide (i∈H)

theorem full_energy {m k : ℕ} {p : Table (Vertex m)} (f : Feasible k p) (full : Fintype.card (Vertex m)≤k) :
    objective p=∑ H,weight p H*(IsingSpatialWitness.energy (stateOf H):ℚ) := by
  have norm := (full_law f full).2
  have bond (b : Edge m) : (if IsingPatchLayout.negative b then agree p (IsingPatchLayout.ends b).1 (IsingPatchLayout.ends b).2
      else 1-agree p (IsingPatchLayout.ends b).1 (IsingPatchLayout.ends b).2)=
      ∑ H,weight p H*(IsingPatchLayout.cost (stateOf H) b:ℚ) := by
    rw [full_agreement f full]
    cases sign : IsingPatchLayout.negative b
    · simp only [Bool.false_eq_true,if_false]
      rw [← norm,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro H _
      by_cases a : (IsingPatchLayout.ends b).1∈H <;> by_cases c : (IsingPatchLayout.ends b).2∈H <;>
        simp [IsingPatchLayout.cost,stateOf,HotChain.mismatch,sign,a,c]
    · simp only [if_true]
      apply Finset.sum_congr rfl
      intro H _
      by_cases a : (IsingPatchLayout.ends b).1∈H <;> by_cases c : (IsingPatchLayout.ends b).2∈H <;>
        simp [IsingPatchLayout.cost,stateOf,HotChain.mismatch,sign,a,c]
  unfold objective
  simp_rw [bond]
  rw [Finset.sum_comm]
  simp only [IsingSpatialWitness.energy,Nat.cast_sum,Finset.mul_sum]

theorem full_lower_bound {m k : ℕ} {p : Table (Vertex m)} (f : Feasible k p)
    (full : Fintype.card (Vertex m)≤k) : 4*(m:ℚ)^2≤objective p := by
  obtain ⟨pos,norm⟩ := full_law f full
  calc _ = ∑ H,weight p H*(4*(m:ℚ)^2) := by rw [← Finset.sum_mul,norm,one_mul]
       _ ≤ ∑ H,weight p H*(IsingSpatialWitness.energy (stateOf H):ℚ) :=
         Finset.sum_le_sum (fun H _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (IsingSpatialWitness.minimum m).1 (stateOf H)) (pos H))
       _ = _ := (full_energy f full).symm

theorem full_excludes {m k : ℕ} (full : Fintype.card (Vertex m)≤k) : Excludes m k := by
  rintro ⟨p,f,low⟩
  unfold target at low
  linarith only [full_lower_bound f full,low]

section PhysicalLaw

variable {X : Type*} [Fintype X] [DecidableEq X]

private def atom (s : X→Bool) : Table X := fun A B =>
  if (∀ i∈A,s i=true) ∧ (∀ i∈B,s i=false) then 1 else 0

/-- A uniformly chosen state and its global spin flip have unbiased sites
and the same energy on every signed pair interaction. -/
def flipLaw (s : X→Bool) : Table X := fun A B => (atom s A B + atom (fun i => !(s i)) A B)/2

private theorem atom_split (s : X→Bool) (A B : Finset X) (i : X) :
    atom s (insert i A) B + atom s A (insert i B) = atom s A B := by
  cases val : s i <;> simp [atom,val]

theorem flip_agreement (s : X→Bool) (u v : X) : agree (flipLaw s) u v = if s u=s v then 1 else 0 := by
  cases a : s u <;> cases b : s v <;> norm_num [agree,flipLaw,atom,a,b]

theorem flip_feasible (s : X→Bool) (k : ℕ) : Feasible k (flipLaw s) := by
  constructor
  · norm_num [flipLaw,atom]
  · intro A B _
    unfold flipLaw atom
    split_ifs <;> norm_num
  · intro A B _ conflict
    obtain ⟨i,ha,hb⟩ := Finset.not_disjoint_iff.mp conflict
    have fails (w : X→Bool) : atom w A B=0 := by
      apply if_neg
      intro ⟨a,b⟩
      exact Bool.noConfusion ((a i ha).symm.trans (b i hb))
    simp [flipLaw,fails]
  · intro A B i _
    unfold flipLaw
    linarith only [atom_split s A B i,atom_split (fun i => !(s i)) A B i]
  · intro u
    cases a : s u <;> norm_num [flipLaw,atom,a]
  · intro c
    let sign (u : X) : ℝ := if s u then 1 else -1
    have product (u v : X) : moment (flipLaw s) u v=sign u*sign v := by
      rw [moment,flip_agreement]
      cases a : s u <;> cases b : s v <;> norm_num [sign,a,b]
    calc 0 ≤ (∑ u,c u*sign u)^2 := sq_nonneg _
         _ = _ := by
           rw [sq,Finset.sum_mul_sum]
           apply Finset.sum_congr rfl
           intro u _
           apply Finset.sum_congr rfl
           intro v _
           rw [product]
           ring

end PhysicalLaw

theorem flip_objective (s : IsingPatchLayout.State (2*m+1)) :
    objective (flipLaw s)=(IsingSpatialWitness.energy s:ℚ) := by
  simp only [objective,flip_agreement,IsingSpatialWitness.energy,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases neg : IsingPatchLayout.negative b <;> cases a : s (IsingPatchLayout.ends b).1 <;>
    cases c : s (IsingPatchLayout.ends b).2 <;> norm_num [IsingPatchLayout.cost,HotChain.mismatch,neg,a,c]

theorem exact_at_full (m k : ℕ) (full : Fintype.card (Vertex m)≤k) :
    (∀ p : Table (Vertex m), Feasible k p → 4*(m:ℚ)^2≤objective p) ∧
    ∃ p : Table (Vertex m), Feasible k p ∧ objective p=4*(m:ℚ)^2 := by
  refine ⟨fun _ f => full_lower_bound f full,?_⟩
  obtain ⟨s,attains⟩ := (IsingSpatialWitness.minimum m).2
  refine ⟨flipLaw s,flip_feasible s k,?_⟩
  rw [flip_objective,attains]
  push_cast
  rfl

end PhysicalPnp.IsingLocalHierarchy
