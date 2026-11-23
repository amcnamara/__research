import PhysicalPnp.ParityWitnessPairs
import PhysicalPnp.IsingLocalHierarchy

/-! Quantify the allowed-error obstruction on an easy family, with arbitrary
hidden dimension, polynomially many parity terms, and positive integer weights. -/

namespace PhysicalPnp.ParityWitnessPairs

open ParityCutRank (Space word)
open ParityWitnessProjection (Represents)
open ParityMinimumBudget (candidates)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

def volume (t r : ℕ) := ∑ j∈Finset.range (r+1),t.choose j

theorem volume_mono {t u r s : ℕ} (tu : t≤u) (rs : r≤s) : volume t r≤volume u s := by
  apply (Finset.sum_le_sum (s:=Finset.range (r+1)) (fun j _=>Nat.choose_le_choose j tu)).trans
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ rs))

theorem volume_needed (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed} (rep : Represents A P want shift allowed (models b))
    (w : Fin t→ℕ) (positive : ∀ i,0<w i) (r : ℕ)
    (limit : ∀ e∈allowed,ParityMinimum.cost w ((word t).symm e)≤r) : 3^b≤volume t r := by
  have h := budget_lower A P rep w positive r limit
  rw [Fin.sum_univ_eq_sum_range] at h
  exact h.trans (volume_mono (le_refl t) (Nat.min_le_right t r))

/-- Compute the last binomial coefficient and the cumulative volume without
constructing supports or building Pascal's entire triangle. -/
def binomialSum (t : ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | j+1 =>
    let q := binomialSum t j
    let next := q.1*(t-j)/(j+1)
    (next,q.2+next)

theorem binomialSum_spec (t r : ℕ) : binomialSum t r=(t.choose r,volume t r) := by
  induction r with
  | zero => simp [binomialSum,volume]
  | succ j ih =>
    simp only [binomialSum,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos j)]
    simp [volume,Finset.sum_range_succ]

theorem numerical_boundary :
    volume 1000 23<3^100 ∧ 3^100≤volume 1000 24 := by
  have v (r : ℕ) : volume 1000 r=(binomialSum 1000 r).2 := by rw [binomialSum_spec]
  rw [v 23,v 24]
  decide

theorem binary_addresses : (2:ℕ)^158<3^100 ∧ 3^100≤(2:ℕ)^159 := by decide

theorem hundred_pairs (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (100+100))
    {want shift allowed} (rep : Represents A P want shift allowed (models 100))
    (w : Fin t→ℕ) (pos : ∀ i,0<w i) (r : ℕ) (terms : t≤1000)
    (limit : ∀ e∈allowed,ParityMinimum.cost w ((word t).symm e)≤r) : 24≤r := by
  by_contra! small
  have h := (volume_needed A P rep w pos r limit).trans (volume_mono terms (show r≤23 by omega))
  exact (not_lt_of_ge h) numerical_boundary.1

theorem insufficient (C d B : ℕ) : ∃ threshold : ℕ,∀ b≥threshold,∀ t,
    t+1≤C*b^d → (candidates t B).length<3^b := by
  obtain ⟨threshold,large⟩ := Filter.eventually_atTop.mp (pow_dominates ((B+1)*C^B) (d*B))
  refine ⟨threshold,?_⟩
  intro b hb t size
  calc (candidates t B).length ≤ (B+1)*(t+1)^B := ParityMinimumBudget.polynomial_bound ..
    _ ≤ (B+1)*(C*b^d)^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size B)
    _ = ((B+1)*C^B)*b^(d*B) := by rw [mul_pow,pow_mul,mul_assoc]
    _ < 2^b := large b hb
    _ ≤ 3^b := Nat.pow_le_pow_left (by decide) b

theorem no_fixed_budget (C d B : ℕ) : ∃ threshold : ℕ,∀ b≥threshold,∀ {h t : ℕ}
    (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed}, Represents A P want shift allowed (models b) → t+1≤C*b^d →
      ∀ (w : Fin t→ℕ), (∀ i,0<w i) → ∃ e∈allowed,B<ParityMinimum.cost w ((word t).symm e) := by
  obtain ⟨start,small⟩ := insufficient C d B
  refine ⟨start,?_⟩
  intro b hb h t A P want shift allowed rep size w positive
  by_contra! all
  exact (not_lt_of_ge ((error_labels A P rep).trans (affordable_patterns w positive B all))) (small b hb t size)

private theorem restrict_budget (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space n)
    {want shift allowed S} (rep : Represents A P want shift allowed S)
    (w : Fin t→ℕ) (B : ℕ) (covered : ∀ v∈S,∃ x,P x+shift=v ∧ A x-want∈allowed ∧
      ParityMinimum.cost w ((word t).symm (A x-want))≤B) :
    Represents A P want shift (allowed.filter (fun e=>ParityMinimum.cost w ((word t).symm e)≤B)) S := by
  intro v
  constructor
  · intro hv
    obtain ⟨x,px,mem,le⟩ := covered v hv
    exact ⟨x,px,Finset.mem_filter.mpr ⟨mem,le⟩⟩
  · rintro ⟨x,px,m⟩
    exact (rep v).2 ⟨x,px,(Finset.mem_filter.mp m).1⟩

/-- One specific visible witness requires a large budget in every one of its
accepted hidden extensions. Superfluous listed labels cannot cause this bound. -/
theorem expensive_witness (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed} (rep : Represents A P want shift allowed (models b))
    (w : Fin t→ℕ) (pos : ∀ i,0<w i) (B : ℕ) (small : volume t B<3^b) :
    ∃ v∈models b,∀ x,P x+shift=v → A x-want∈allowed →
      B<ParityMinimum.cost w ((word t).symm (A x-want)) := by
  by_contra! covered
  have trunc := restrict_budget A P rep w B covered
  exact (not_lt_of_ge (volume_needed A P trunc w pos B (fun _ he=>(Finset.mem_filter.mp he).2))) small

theorem hundredth_witness (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (100+100))
    {want shift allowed} (rep : Represents A P want shift allowed (models 100))
    (w : Fin t→ℕ) (pos : ∀ i,0<w i) (terms : t≤1000) :
    ∃ v∈models 100,∀ x,P x+shift=v → A x-want∈allowed →
      24≤ParityMinimum.cost w ((word t).symm (A x-want)) :=
  expensive_witness A P rep w pos 23 ((volume_mono terms (le_refl 23)).trans_lt numerical_boundary.1)

theorem eventually_expensive (C d B : ℕ) : ∃ start : ℕ,∀ b≥start,∀ {h t : ℕ}
    (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed}, Represents A P want shift allowed (models b) → t+1≤C*b^d →
      ∀ (w : Fin t→ℕ), (∀ i,0<w i) → ∃ v∈models b,∀ x,P x+shift=v → A x-want∈allowed →
        B<ParityMinimum.cost w ((word t).symm (A x-want)) := by
  obtain ⟨start,h⟩ := no_fixed_budget C d B
  refine ⟨start,?_⟩
  intro b hb u t A P want shift allowed rep size w pos
  by_contra! covered
  obtain ⟨e,he,big⟩ := h b hb A P (restrict_budget A P rep w B covered) size w pos
  exact (not_lt_of_ge (Finset.mem_filter.mp he).2) big

end PhysicalPnp.ParityWitnessPairs
