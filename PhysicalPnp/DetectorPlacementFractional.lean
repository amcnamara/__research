import PhysicalPnp.DetectorPlacementAccuracy

/-! Fractional coverage budgets the sum of site weights and asks for one
unit in every emitted pattern. The four clauses on two bits exhibit the
difference between this relaxation and one-copy probability on an actual
budgeted placement. Randomization before emission permits the placement and
its joint measurement to depend on a shared seed. -/
namespace PhysicalPnp.DetectorPlacementFractional

open scoped BigOperators
open Std.Sat DetectorPlacement DetectorPlacementMeasurement
open FixedSearchFingerprint (Effect)

def Feasible (F : CNF (Fin n)) (w : Site n → ℝ) : Prop :=
  (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧ (∑ s, w s) ≤ (n : ℝ)+1 ∧
    ∀ p ∈ padded F, 1 ≤ ∑ s ∈ p, w s

noncomputable def half (n : ℕ) : Site n → ℝ
  | .inl _ => 1/2
  | .inr false => 1
  | .inr true => 0

theorem half_total (n : ℕ) : (∑ s, half n s) = (n : ℝ)+1 := by
  simp [Site,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,half]

theorem half_row (c : CNF.Clause (Fin n)) :
    (∑ s ∈ row c, half n s) = (c.toFinset.card : ℝ)/2 := by
  have apart : beacon ∉ (c.map signal).toFinset := by simp [signal,beacon]
  have sites : (c.map signal).toFinset = c.toFinset.image signal := by ext i; simp
  have inj : Function.Injective (@signal n) := Sum.inl_injective
  rw [row,Finset.sum_insert apart,sites,Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  simp [beacon,signal,half,div_eq_mul_inv]

theorem half_iff (F : CNF (Fin n)) :
    Feasible F (half n) ↔ ∀ c ∈ F, 2 ≤ c.toFinset.card := by
  constructor
  · intro feasible c mem
    have listed : row c ∈ patterns F := by
      simp only [patterns,List.mem_cons,List.mem_append,List.mem_map]
      exact Or.inr ⟨c,mem,rfl⟩
    have cover := feasible.2.2 (row c) ((padded_mem F _).mpr (Or.inl listed))
    rw [half_row] at cover
    exact_mod_cast (by linarith : (2 : ℝ) ≤ c.toFinset.card)
  · intro enough
    refine ⟨?_,(half_total n).le,?_⟩
    · rintro (l|b)
      · norm_num [half]
      · cases b <;> norm_num [half]
    · intro p belongs
      rcases (padded_mem F p).mp belongs with old|rfl
      · have alternatives : p={anchor} ∨ (∃ i, pair i=p) ∨ ∃ c∈F, row c=p := by
          simpa [patterns,or_assoc] using old
        rcases alternatives with rfl|⟨i,rfl⟩|⟨c,mem,rfl⟩
        · simp [anchor,half]
        · norm_num [pair,signal,half]
        · rw [half_row]
          have count : (2 : ℝ) ≤ c.toFinset.card := by exact_mod_cast enough c mem
          linarith
      · simp [filler,anchor,beacon,half]

/-- The half vector is even the incidence average of two legal layouts,
one selecting every negative site and one selecting every positive site. -/
theorem half_is_average (s : Site n) :
    (((if s ∈ DetectorPlacement.layout (fun _ : Fin n => false) then 1 else 0 : ℝ) +
      (if s ∈ DetectorPlacement.layout (fun _ : Fin n => true) then 1 else 0 : ℝ)) / 2) = half n s := by
  rcases s with ⟨i,b⟩|b
  · change (((if signal (i,b) ∈ DetectorPlacement.layout (fun _ : Fin n => false) then 1 else 0 : ℝ)+
      (if signal (i,b) ∈ DetectorPlacement.layout (fun _ : Fin n => true) then 1 else 0 : ℝ))/2)=_
    cases b <;> norm_num [half]
  · cases b with
    | false =>
      change ((if anchor ∈ DetectorPlacement.layout (fun _ : Fin n => false) then 1 else 0 : ℝ) +
        (if anchor ∈ DetectorPlacement.layout (fun _ : Fin n => true) then 1 else 0 : ℝ))/2 = 1
      norm_num
    | true =>
      change ((if beacon ∈ DetectorPlacement.layout (fun _ : Fin n => false) then 1 else 0 : ℝ) +
        (if beacon ∈ DetectorPlacement.layout (fun _ : Fin n => true) then 1 else 0 : ℝ))/2 = 0
      norm_num

/-- Every setting falsifies one of the four distinct signed binary clauses. -/
def board : CNF (Fin 2) :=
  [[(0,false),(1,false)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,true)]]

theorem board_unsat : ¬ ∃ x, board.eval x=true := by decide

theorem board_rows : board.Nodup ∧ ∀ c∈board, (c.map Prod.fst).Nodup ∧ c.length=2 := by decide

theorem board_fractional : Feasible board (half 2) :=
  (half_iff board).mpr (by decide)

theorem board_slots : (padded board).length=8 := by
  rw [padded_length,seedBits,pattern_count]
  change 2^((7:ℕ).log2+1)=8
  have low : 2 ≤ (7:ℕ).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have high : (7:ℕ).log2 < 3 := (Nat.log2_lt (by decide)).mpr (by decide)
  rw [show (7:ℕ).log2=2 by omega]
  decide

theorem board_optimal : IsGreatest (available board) (7/8 : ℝ) := by
  have actual := optimal board
  rw [best,if_neg board_unsat,board_slots] at actual
  norm_num at actual ⊢
  exact actual

/-- A finite probability law may choose both installed sensors and their
joint quantum effect. Each chosen layout respects the budget. The law is
the same under reference and excited emission. -/
theorem randomized_le (F : CNF (Fin n)) {K : Type*} [Fintype K]
    (π : K→ℝ) (nonneg : ∀ k, 0 ≤ π k) (normalized : ∑ k, π k = 1)
    (S : K → Pattern n) (budget : ∀ k, (S k).card ≤ n+1) (E : ∀ k, Effect (Observation (S k))) :
    (∑ k, π k * gap (padded F) (S k) (E k)) ≤ best F := by
  calc
    _ ≤ ∑ k, π k * best F := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      ((optimal F).2 ⟨S k,budget k,E k,rfl⟩) (nonneg k)
    _ = _ := by rw [←Finset.sum_mul,normalized,one_mul]

theorem board_randomized {K : Type*} [Fintype K] (π : K→ℝ) (nonneg : ∀ k, 0 ≤ π k)
    (normalized : ∑ k, π k = 1) (S : K → Pattern 2) (budget : ∀ k, (S k).card ≤ 3)
    (E : ∀ k, Effect (Observation (S k))) :
    (∑ k, π k * gap (padded board) (S k) (E k)) ≤ 7/8 := by
  have h := randomized_le board π nonneg normalized S budget E
  rw [best,if_neg board_unsat,board_slots] at h
  norm_num at h ⊢
  exact h

end PhysicalPnp.DetectorPlacementFractional
