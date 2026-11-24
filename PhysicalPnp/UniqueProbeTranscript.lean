import PhysicalPnp.UniqueProbeTranscriptCore

/-! Finite mixtures of adaptive readers with shared, input-independent
random seeds. The same seed is used to couple a marked run to its
baseline run. Only seeds rejecting the baseline can increase acceptance.
The charge uses the queries actually made on that seed's baseline path. -/
namespace PhysicalPnp.UniqueProbeTranscript

variable {T Q R S 𝕜 : Type*} [Fintype T] [DecidableEq T] [Fintype S]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

structure Mixture (S Q R 𝕜 : Type*) [Fintype S] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] where
  weight : S→𝕜
  nonneg : ∀s,0≤weight s
  mass : ∑s,weight s=1
  tree : S→Tree Q R

def indicator (b : Bool) : 𝕜 := if b then 1 else 0

namespace Mixture

def accept (M : Mixture S Q R 𝕜) (oracle : Q→R) : 𝕜 :=
  ∑s,M.weight s*indicator ((M.tree s).run oracle)

def expected (M : Mixture S Q R 𝕜) (oracle : Q→R) : 𝕜 :=
  ∑s,M.weight s*((M.tree s).cost oracle:𝕜)

/-- Only baseline-rejecting seeds are charged in the stronger comparison. -/
def rejectCost (M : Mixture S Q R 𝕜) (base : Q→R) : 𝕜 :=
  ∑s,M.weight s*(if (M.tree s).run base then 0 else ((M.tree s).cost base:𝕜))

theorem reject_le_expected (M : Mixture S Q R 𝕜) (base : Q→R) : M.rejectCost base≤M.expected base := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (M.nonneg s)
  cases (M.tree s).run base <;> simp

theorem reject_le_supported_cap (M : Mixture S Q R 𝕜) (base : Q→R) (cap : ℕ)
    (limit : ∀s,0<M.weight s → (M.tree s).cost base≤cap) : M.rejectCost base≤(1-M.accept base)*cap := by
  have mass : (∑s,M.weight s*(1-indicator ((M.tree s).run base)))=1-M.accept base := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,M.mass,accept]
  rw [←mass,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  by_cases pos : 0<M.weight s
  · cases h : (M.tree s).run base
    · simp only [h,indicator,Bool.false_eq_true,if_false,sub_zero,mul_one]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (limit s pos)) (M.nonneg s)
    · simp [h,indicator]
  · simp [le_antisymm (le_of_not_gt pos) (M.nonneg s)]

theorem reject_le_cap (M : Mixture S Q R 𝕜) (base : Q→R) (cap : ℕ)
    (limit : ∀s,(M.tree s).cost base≤cap) : M.rejectCost base≤(1-M.accept base)*cap :=
  M.reject_le_supported_cap base cap (fun s _=>limit s)

end Mixture

private theorem path_advantage (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (tree : Tree Q R) :
    (∑i,((indicator (tree.run (yes i)):𝕜)-indicator (tree.run base))) ≤
      if tree.run base then 0 else (tree.cost base:𝕜) := by
  cases h : tree.run base
  · simp only [indicator,Bool.false_eq_true,if_false,sub_zero]
    calc
      _ ≤ ∑i : T,if i∈tree.covered cover base then (1:𝕜) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases mem : i∈tree.covered cover base
        · cases tree.run (yes i) <;> simp [mem]
        · rw [(miss cover base yes same tree i mem).2,h]
          simp [mem]
      _ = ((tree.covered cover base).card:𝕜) := by simp
      _ ≤ _ := by exact_mod_cast (show (tree.covered cover base).card≤tree.cost base by
                    simpa only [one_mul] using tree.coverage_bound cover base 1 one)
  · simp only [indicator,if_true]
    apply Finset.sum_nonpos
    intro i _
    cases tree.run (yes i) <;> norm_num

theorem aggregate_advantage (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜) :
    (∑i,(M.accept (yes i)-M.accept base))≤M.rejectCost base := by
  calc
    _ = ∑i,∑s,M.weight s*(indicator ((M.tree s).run (yes i))-indicator ((M.tree s).run base)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Mixture.accept,mul_sub,Finset.sum_sub_distrib]
    _ = ∑s,M.weight s*∑i,(indicator ((M.tree s).run (yes i))-indicator ((M.tree s).run base)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left
      (path_advantage cover base yes same one (M.tree s)) (M.nonneg s))

theorem charged (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜)
    (p : 𝕜) (good : ∀i,p≤M.accept (yes i)) :
    (Fintype.card T:𝕜)*(p-M.accept base)≤M.rejectCost base := by
  calc
    _ = ∑_ : T,(p-M.accept base) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ∑i,(M.accept (yes i)-M.accept base) := Finset.sum_le_sum (fun i _=>sub_le_sub_right (good i) _)
    _ ≤ _ := aggregate_advantage cover base yes same one M

theorem mixed_count (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜)
    (no : M.accept base≤1/3) (good : ∀i,2/3≤M.accept (yes i)) :
    (Fintype.card T:𝕜)/3≤M.expected base := by
  have margin : (1:𝕜)/3≤2/3-M.accept base := by linarith
  calc
    _ = (Fintype.card T:𝕜)*(1/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left margin (Nat.cast_nonneg _)
    _ ≤ _ := (charged cover base yes same one M (2/3) good).trans (M.reject_le_expected base)

/-- A cap on each seed's baseline path is enough. The worst case over all
inputs and random seeds is at least this large. -/
theorem supported_worst_count (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜)
    (no : M.accept base≤1/3) (good : ∀i,2/3≤M.accept (yes i)) (cap : ℕ)
    (limit : ∀s,0<M.weight s → (M.tree s).cost base≤cap) : Fintype.card T≤2*cap := by
  have budget := (charged cover base yes same one M (2/3) good).trans (M.reject_le_supported_cap base cap limit)
  have factor : 1-M.accept base≤2*(2/3-M.accept base) := by linarith
  have scaled := mul_le_mul_of_nonneg_left factor (Nat.cast_nonneg (Fintype.card T) : (0:𝕜)≤_)
  have pos : 0<1-M.accept base := by linarith
  suffices bound : (Fintype.card T:𝕜)≤2*cap by exact_mod_cast bound
  by_contra! small
  have strict := mul_lt_mul_of_pos_right small pos
  nlinarith only [scaled,budget,strict]

theorem worst_count (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜)
    (no : M.accept base≤1/3) (good : ∀i,2/3≤M.accept (yes i)) (cap : ℕ)
    (limit : ∀s,(M.tree s).cost base≤cap) : Fintype.card T≤2*cap :=
  supported_worst_count cover base yes same one M no good cap (fun s _=>limit s)

theorem positive_seed (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (M : Mixture S Q R 𝕜)
    (no : M.accept base≤1/3) (good : ∀i,2/3≤M.accept (yes i)) :
    ∃s,0<M.weight s ∧ (Fintype.card T+1)/2≤(M.tree s).cost base := by
  by_contra! small
  by_cases zero : Fintype.card T=0
  · have someWeight : ∃s,0<M.weight s := by
      by_contra! none
      have allZero : ∀s,M.weight s=0 := fun s=>le_antisymm (none s) (M.nonneg s)
      have total := M.mass
      simp [allZero] at total
    obtain ⟨s,pos⟩ := someWeight
    have h := small s pos
    omega
  · have impossible := supported_worst_count cover base yes same one M no good
      ((Fintype.card T+1)/2-1) (fun s pos=>by have h := small s pos; omega)
    omega

end PhysicalPnp.UniqueProbeTranscript
