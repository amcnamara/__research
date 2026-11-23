import PhysicalPnp.IsingFanoCharges

/-! A sharp upper bound on the total alignment of 28 binary signs with the
seven point coordinates of the Fano frame. -/

namespace PhysicalPnp.IsingFanoAlignment

open IsingFano (Point Line Reading coeff hadamard point)
open QuadraticPhase (sign)

def amplitude (s : Reading → Bool) (p : Point) := IsingParityWitness.signed (fun i => coeff i p) s

/-- A balanced block loads just one point with magnitude 4. An odd block
loads all three by 2. The zero block is dominated by either choice. -/
private def cap (choice : Fin 4) (j : Fin 3) : ℤ :=
  if choice=3 then 2 else if choice.val=j.val then 4 else 0

private def block (s : Fin 4 → Bool) (j : Fin 3) := ∑ k, hadamard k j*sign (s k)

private theorem block_choice : ∀ s : Fin 4 → Bool, ∃ c : Fin 4, ∀ j, |block s j|≤cap c j := by
  decide +kernel

private def load (f : Line → Fin 4) (p : Point) := ∑ l, ∑ j : Fin 3, if point l j=p then cap (f l) j else 0

private theorem load_dominates (s : Reading → Bool) : ∃ f : Line → Fin 4, ∀ p, |amplitude s p|≤load f p := by
  choose f h using fun l : Line => block_choice (fun k => s (l,k))
  refine ⟨f,fun p => ?_⟩
  have expand : amplitude s p=∑ l,∑ j : Fin 3,if point l j=p then block (fun k => s (l,k)) j else 0 := by
    simp only [amplitude,IsingParityWitness.signed,Fintype.sum_prod_type,coeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : point l j=p <;> simp [eq,block]
  rw [expand]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases eq : point l j=p <;> simp [eq,h]

/-- Written in point incidence order so verification enumerates only four
possible loads per line, irrespective of spin orientations. -/
private def seven (a b c d e f g : Fin 4) :=
  (cap a 0+cap b 0+cap c 0)^2 + (cap a 1+cap d 0+cap e 0)^2 +
  (cap a 2+cap f 0+cap g 0)^2 + (cap b 1+cap d 1+cap f 1)^2 +
  (cap b 2+cap e 1+cap g 1)^2 + (cap c 1+cap d 2+cap g 2)^2 +
  (cap c 2+cap e 2+cap f 2)^2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem max_load : ∀ a b c d e f g, seven a b c d e f g≤300 := by decide +kernel

theorem alignment_bound (s : Reading → Bool) : (∑ p,(amplitude s p)^2)≤300 := by
  obtain ⟨f,dominates⟩ := load_dominates s
  calc
    _ ≤ ∑ p,(load f p)^2 := Finset.sum_le_sum fun p _ => by
      rw [← sq_abs (amplitude s p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (dominates p) _
    _ = seven (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
      simp [load,seven,point,Fin.sum_univ_succ,add_assoc]
    _ ≤ _ := max_load _ _ _ _ _ _ _

/-- The expected squared amplitudes for a proposed pair table. -/
noncomputable def score (M : Reading→Reading→ℝ) :=
  ∑ p : Point, IsingParityWitness.form (fun i => coeff i p) M

theorem law_bound {S : Type*} [Fintype S] (p : S→ℝ) (obs : S→Reading→Bool)
    (nonnegative : ∀ s,0≤p s) (normalized : ∑ s,p s=1) :
    score (IsingParityWitness.moment p obs)≤300 := by
  simp only [score,IsingParityWitness.expectation]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s,p s*((∑ j,(amplitude (obs s) j)^2:ℤ):ℝ) := by
      simp [amplitude,Finset.mul_sum]
    _ ≤ ∑ s,p s*300 := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast alignment_bound (obs s)) (nonnegative s)
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

end PhysicalPnp.IsingFanoAlignment
