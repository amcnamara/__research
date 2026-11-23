import PhysicalPnp.SignedCut
import Mathlib.Tactic

/-! Overwriting a small Boolean block gives a conditional lower bound on the
Gibbs weight of any prescribed pattern, for every configuration of its exterior. -/

namespace PhysicalPnp.GibbsPatterns

noncomputable section

variable {V I J K : Type*}

abbrev Spins (V : Type*) := V → Bool

structure Pattern (V : Type*) where
  sites : Finset V
  value : V → Bool

namespace Pattern

def occurs (P : Pattern V) (x : Spins V) := ∀ v ∈ P.sites, x v = P.value v

def overwrite [DecidableEq V] (P : Pattern V) (x : Spins V) (v : V) := if v∈P.sites then P.value v else x v

theorem occurs_overwrite [DecidableEq V] (P : Pattern V) (x : Spins V) : P.occurs (P.overwrite x) :=
  fun _ hv => if_pos hv

theorem other_unchanged [DecidableEq V] (P Q : Pattern V) (apart : Disjoint P.sites Q.sites) (x : Spins V) :
    Q.occurs (P.overwrite x) ↔ Q.occurs x := by
  have eq (v) (h : v∈Q.sites) : P.overwrite x v=x v := if_neg (fun o => Finset.disjoint_left.mp apart o h)
  exact ⟨fun yes v hv => (eq v hv).symm.trans (yes v hv),fun yes v hv => (eq v hv).trans (yes v hv)⟩

/-- Retaining the erased bits makes the overwrite map injective. -/
def record [DecidableEq V] (P : Pattern V) : Spins V ↪ Spins V × (P.sites → Bool) where
  toFun x := (P.overwrite x,fun v => x v)
  inj' := by
    intro x y same
    funext v
    by_cases inside : v∈P.sites
    · exact congrFun (congrArg Prod.snd same) ⟨v,inside⟩
    · have h : P.overwrite x v=P.overwrite y v := congrFun (congrArg Prod.fst same) v
      simpa only [overwrite,if_neg inside] using h

end Pattern

section Weights

variable [Fintype V] [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mass (E : Spins V → ℕ) (z : K) (event : Spins V → Prop) : K := by
  classical exact ∑ x, if event x then z^(E x) else 0

def probability (E : Spins V → ℕ) (z : K) (event : Spins V → Prop) :=
  mass E z event / mass E z (fun _ => True)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split (E : Spins V → ℕ) (z : K) (old event : Spins V → Prop) :
    mass E z old = mass E z (fun x => old x ∧ event x) + mass E z (fun x => old x ∧ ¬event x) := by
  classical
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases a : old x <;> by_cases b : event x <;> simp [a,b]

theorem mass_nonneg (E : Spins V → ℕ) {z : K} (hz : 0≤z) (event : Spins V → Prop) :
    0≤mass E z event := Finset.sum_nonneg (fun x _ => by split <;> first | exact pow_nonneg hz _ | exact le_rfl)

theorem total_pos (E : Spins V → ℕ) {z : K} (hz : 0<z) : 0<mass E z (fun _ => True) := by
  classical
  simp only [mass,if_true]
  exact Finset.sum_pos (fun _ _ => pow_pos hz _) Finset.univ_nonempty

theorem mass_mono (E : Spins V → ℕ) {z : K} (hz : 0≤z) {small large : Spins V → Prop}
    (included : ∀ x, small x → large x) : mass E z small ≤ mass E z large := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hs : small x
  · simp [hs,included x hs]
  · by_cases hl : large x <;> simp [hs,hl,pow_nonneg hz]

/-- With any previously imposed event preserved by the overwrite, each lost string of
block bits is charged at most once to its new configuration. Exterior correlations are arbitrary. -/
theorem force_mass (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (B : ℕ) (cost : ∀ x, E (P.overwrite x) ≤ E x+B) (old : Spins V → Prop)
    (preserve : ∀ x, old x → old (P.overwrite x)) :
    z^B * mass E z old ≤ (2:K)^P.sites.card * mass E z (fun x => old x ∧ P.occurs x) := by
  classical
  let w (t : Spins V × (P.sites → Bool)) : K := if old t.1 ∧ P.occurs t.1 then z^(E t.1) else 0
  have pos (t) : 0≤w t := by dsimp only [w]; split <;> first | exact pow_nonneg positive.le _ | exact le_rfl
  have term (x : Spins V) : z^B*(if old x then z^(E x) else 0) ≤ w (P.record x) := by
    by_cases keep : old x
    · change _ ≤ if old (P.overwrite x) ∧ P.occurs (P.overwrite x) then z^(E (P.overwrite x)) else 0
      rw [if_pos keep,if_pos ⟨preserve x keep,P.occurs_overwrite x⟩,mul_comm,← pow_add]
      exact pow_le_pow_of_le_one positive.le cold (cost x)
    · simpa only [if_neg keep,mul_zero] using pos (P.record x)
  calc
    z^B * mass E z old ≤ ∑ x, w (P.record x) := by
      rw [mass,Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => term x)
    _ = ∑ t ∈ Finset.univ.map P.record, w t := by simp
    _ ≤ ∑ t, w t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => pos t)
    _ = (2:K)^P.sites.card * mass E z (fun x => old x ∧ P.occurs x) := by
      rw [Fintype.sum_prod_type]
      simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
        Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum,mass]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : old x ∧ P.occurs x <;> simp [h]

theorem conditional_occurrence (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (s B : ℕ) (small : P.sites.card≤s) (cost : ∀ x, E (P.overwrite x) ≤ E x+B)
    (old : Spins V → Prop) (preserve : ∀ x, old x → old (P.overwrite x)) :
    z^B/(2:K)^s * mass E z old ≤ mass E z (fun x => old x ∧ P.occurs x) := by
  have forced := force_mass E positive cold P B cost old preserve
  have scale : (2:K)^P.sites.card ≤ (2:K)^s := pow_le_pow_right₀ (by norm_num) small
  have cmp := forced.trans (mul_le_mul_of_nonneg_right scale (mass_nonneg E positive.le _))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [mul_comm (mass E z (fun x => old x ∧ P.occurs x))] using cmp

theorem conditional_avoidance (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (s B : ℕ) (small : P.sites.card≤s) (cost : ∀ x, E (P.overwrite x) ≤ E x+B)
    (old : Spins V → Prop) (preserve : ∀ x, old x → old (P.overwrite x)) :
    mass E z (fun x => old x ∧ ¬P.occurs x) ≤ (1-z^B/(2:K)^s) * mass E z old := by
  have prob := conditional_occurrence E positive cold P s B small cost old preserve
  rw [sub_mul,one_mul]
  linarith only [prob,split E z old P.occurs]

/-- Any exterior event can condition the Gibbs law as long as it has positive mass. -/
theorem exterior_rate (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (s B : ℕ) (small : P.sites.card≤s) (cost : ∀ x, E (P.overwrite x) ≤ E x+B)
    (old : Spins V → Prop) (exterior : ∀ x y, (∀ v, v∉P.sites → x v=y v) → old x → old y)
    (live : 0<mass E z old) :
    z^B/(2:K)^s ≤ mass E z (fun x => old x ∧ P.occurs x) / mass E z old :=
  (le_div_iff₀ live).mpr (conditional_occurrence E positive cold P s B small cost old
    (fun x => exterior x (P.overwrite x) (fun _ h => (if_neg h).symm)))

def avoids (P : I → Pattern V) (chosen : Finset I) (x : Spins V) := ∀ i ∈ chosen, ¬(P i).occurs x

/-- Disjoint patterns survive the same finite-energy estimate after conditioning on
any exterior event, even when its Gibbs weight is arbitrarily small. -/
theorem restricted_avoid_mass (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) 
    (event : Spins V → Prop) (preserve : ∀ i x, event x → event ((P i).overwrite x)) (U : Finset I) :
    mass E z (fun x => event x ∧ avoids P U x) ≤ (1-z^B/(2:K)^s)^U.card * mass E z event := by
  classical
  have survival : 0≤1-z^B/(2:K)^s := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    exact (pow_le_one₀ positive.le cold).trans (one_le_pow₀ (by norm_num))
  induction U using Finset.induction_on with
  | empty =>
    have eq : avoids P ∅ = fun _ => True := by funext x; simp [avoids]
    simp [eq]
  | @insert i U fresh ih =>
    have keep (x) (kept : event x ∧ avoids P U x) : event ((P i).overwrite x) ∧ avoids P U ((P i).overwrite x) := by
      refine ⟨preserve i x kept.1,?_⟩
      intro j hj matchJ
      have ne : i≠j := fun e => fresh (e ▸ hj)
      exact kept.2 j hj (((P i).other_unchanged _ (apart i j ne) x).mp matchJ)
    have join : (fun x => event x ∧ avoids P (insert i U) x) = fun x => (event x ∧ avoids P U x) ∧ ¬(P i).occurs x := by
      funext x
      apply propext
      simp [avoids,and_assoc,and_comm,and_left_comm]
    rw [join,Finset.card_insert_of_not_mem fresh,pow_succ]
    apply (conditional_avoidance E positive cold (P i) s B (small i) (cost i) _ keep).trans
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left ih survival
      _ = _ := by ring

theorem avoid_mass (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) (U : Finset I) :
    mass E z (avoids P U) ≤ (1-z^B/(2:K)^s)^U.card * mass E z (fun _ => True) := by
  simpa only [true_and] using restricted_avoid_mass E positive cold P s B apart small cost
    (fun _ => True) (fun _ _ _ => trivial) U

/-- At equilibrium every test is conditioned on avoiding the preceding blocks. -/
theorem avoidance [Fintype I] (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) :
    probability E z (fun x => ∀ i, ¬(P i).occurs x) ≤ (1-z^B/(2:K)^s)^(Fintype.card I) := by
  apply (div_le_iff₀ (total_pos E positive)).mpr
  have eq : avoids P Finset.univ = fun x => ∀ i, ¬(P i).occurs x := by funext x; simp [avoids]
  simpa only [eq,Finset.card_univ] using avoid_mass E positive cold P s B apart small cost Finset.univ

theorem event_bound [Fintype I] (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B)
    (event : Spins V → Prop) (excludes : ∀ x, event x → ∀ i, ¬(P i).occurs x) :
    probability E z event ≤ (1-z^B/(2:K)^s)^(Fintype.card I) :=
  (div_le_div_of_nonneg_right (mass_mono E positive.le excludes) (total_pos E positive).le).trans
    (avoidance E positive cold P s B apart small cost)

end Weights

section Bonds

variable [Fintype J] [DecidableEq V]

def neighbors (G : SignedCut.Network V J) (i : V) : Finset J :=
  Finset.univ.filter (fun e => G.left e=i ∨ G.right e=i)

def incident (G : SignedCut.Network V J) (A : Finset V) : Finset J :=
  Finset.univ.filter (fun e => G.left e∈A ∨ G.right e∈A)

/-- Count a touched unit bond only once, including loops and edges internal to the block. -/
theorem change_energy (G : SignedCut.Network V J) (A : Finset V) (x y : Spins V)
    (same : ∀ i, i∉A → y i=x i) : SignedCut.energy G y ≤ SignedCut.energy G x + (incident G A).card := by
  rw [SignedCut.energy,SignedCut.energy,incident,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases touch : G.left e∈A ∨ G.right e∈A
  · rw [if_pos touch]
    have unit : SignedCut.cost G y e≤1 := by
      unfold SignedCut.cost IsingSignedPatch.edgeCost HotChain.mismatch
      split_ifs <;> omega
    omega
  · have left := same (G.left e) (fun h => touch (.inl h))
    have right := same (G.right e) (fun h => touch (.inr h))
    simp only [if_neg touch,Nat.add_zero,SignedCut.cost,left,right,le_refl]

theorem update_energy (G : SignedCut.Network V J) (i : V) (b : Bool) (x : Spins V) :
    SignedCut.energy G (Function.update x i b) ≤ SignedCut.energy G x + (neighbors G i).card := by
  have eq : incident G {i}=neighbors G i := by ext e; simp [incident,neighbors]
  rw [← eq]
  exact change_energy G {i} _ _ fun v hv => Function.update_of_ne (fun h => hv (Finset.mem_singleton.mpr h)) _ _

theorem overwrite_energy (G : SignedCut.Network V J) (P : Pattern V) (x : Spins V) :
    SignedCut.energy G (P.overwrite x) ≤ SignedCut.energy G x + (incident G P.sites).card :=
  change_energy G P.sites x (P.overwrite x) (fun _ hv => if_neg hv)

theorem incident_bound (G : SignedCut.Network V J) (A : Finset V) (D : ℕ)
    (degree : ∀ v ∈ A, (neighbors G v).card≤D) : (incident G A).card ≤ A.card*D := by
  classical
  have eq : incident G A = A.biUnion (neighbors G) := by
    ext e
    constructor
    · intro h
      rcases (Finset.mem_filter.mp h).2 with hl|hr
      · exact Finset.mem_biUnion.mpr ⟨_,hl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨_,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr rfl⟩⟩
    · intro h
      obtain ⟨v,hv,atV⟩ := Finset.mem_biUnion.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases (Finset.mem_filter.mp atV).2 with hl|hr
      · exact .inl (hl ▸ hv)
      · exact .inr (hr ▸ hv)
  rw [eq]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum degree).trans_eq (by simp))

end Bonds

theorem update_patch (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N)
    (b : Bool) (x : IsingPatchLayout.State N) :
    IsingSignedPatch.physicalEnergy neg (Function.update x i b) ≤ IsingSignedPatch.physicalEnergy neg x + 4 :=
  (update_energy (SignedCut.ofPatch neg) i b x).trans (Nat.add_le_add_left (IsingPatchLayout.degree i) _)

/-- An explicitly numbered block specifies its values at the designated spin coordinates. -/
def ofEmbedding [DecidableEq V] (a : Fin s ↪ V) (bits : Fin s → Bool) : Pattern V where
  sites := Finset.univ.map a
  value v := decide (∃ j, a j=v ∧ bits j=true)

theorem occurs_embedding [DecidableEq V] (a : Fin s ↪ V) (bits : Fin s → Bool) (x : Spins V) :
    (ofEmbedding a bits).occurs x ↔ ∀ j, x (a j)=bits j := by
  have entry (j : Fin s) : (ofEmbedding a bits).value (a j)=bits j := by simp [ofEmbedding]
  constructor
  · exact fun h j => (h (a j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)).trans (entry j)
  · intro h v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact (h j).trans (entry j).symm

theorem embed_disjoint [DecidableEq V] (a : I → Fin s ↪ V) (bits : I → Fin s → Bool)
    (distinct : Function.Injective (fun p : I × Fin s => a p.1 p.2)) {i j : I} (different : i≠j) :
    Disjoint (ofEmbedding (a i) (bits i)).sites (ofEmbedding (a j) (bits j)).sites := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨u,_,eu⟩ := Finset.mem_map.mp hv
  obtain ⟨w,_,ew⟩ := Finset.mem_map.mp hw
  exact different (congrArg Prod.fst (distinct (a₁:=(i,u)) (a₂:=(j,w)) (eu.trans ew.symm)))

theorem avoid_embeddings [Fintype V] [DecidableEq V] [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1) (a : I → Fin s ↪ V) (bits : I → Fin s → Bool)
    (distinct : Function.Injective (fun q : I × Fin s => a q.1 q.2)) (B : ℕ)
    (cost : ∀ i x, E ((ofEmbedding (a i) (bits i)).overwrite x) ≤ E x+B)
    (event : Spins V → Prop) (excludes : ∀ x, event x → ∀ i, ¬∀ j, x (a i j)=bits i j) :
    probability E z event ≤ (1-z^B/(2:K)^s)^(Fintype.card I) :=
  event_bound E positive cold (fun i => ofEmbedding (a i) (bits i)) s B
    (fun _ _ d => embed_disjoint a bits distinct d) (fun _ => by simp [ofEmbedding]) cost event
    (fun x h i w => excludes x h i ((occurs_embedding _ _ _).mp w))

theorem avoid_signed_patch [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (neg : IsingPatchNetwork.Cable N → Bool) {z : K} (positive : 0<z) (cold : z≤1)
    (a : I → Fin s ↪ IsingPatchLayout.Spin N) (bits : I → Fin s → Bool)
    (distinct : Function.Injective (fun q : I × Fin s => a q.1 q.2))
    (event : IsingPatchLayout.State N → Prop) (excludes : ∀ x, event x → ∀ i, ¬∀ j, x (a i j)=bits i j) :
    probability (IsingSignedPatch.physicalEnergy neg) z event ≤ (1-z^(s*4)/(2:K)^s)^(Fintype.card I) := by
  apply avoid_embeddings (IsingSignedPatch.physicalEnergy neg) positive cold a bits distinct (s*4) _ event excludes
  intro i x
  let P := ofEmbedding (a i) (bits i)
  have bound := incident_bound (SignedCut.ofPatch neg) P.sites 4 (fun v _ => IsingPatchLayout.degree v)
  have num : P.sites.card=s := by simp [P,ofEmbedding]
  rw [num] at bound
  exact (overwrite_energy (SignedCut.ofPatch neg) P x).trans (Nat.add_le_add_left bound _)

end

end PhysicalPnp.GibbsPatterns
