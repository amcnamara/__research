import PhysicalPnp.IsingCovariance
import PhysicalPnp.QuadraticPhase

/-! Integer-charge inequalities for binary spin moments. An odd total charge gives a unit
lower bound on the squared signed charge. This is the parity case of the cut-polytope gap
inequalities of [Laurent and Poljak](https://doi.org/10.1006/eujc.1996.0020). -/
namespace PhysicalPnp.IsingParityWitness

open QuadraticPhase (sign Meter)

/-- A common spin flip changes the sign of its integer charge. -/
def signed [Fintype I] (c : I → ℤ) (x : I → Bool) : ℤ := ∑ i, c i * sign (x i)

theorem signed_identity [Fintype I] (c : I → ℤ) (x : I → Bool) :
    signed c x = (∑ i, c i) - 2 * ∑ i, if x i then c i else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [sign,h]; ring

theorem same_parity [Fintype I] (c : I → ℤ) (x : I → Bool) :
    signed c x % 2 = (∑ i, c i) % 2 := by rw [signed_identity]; omega

private theorem unit_square {a : ℤ} (h : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne h with ha | ha
  · have : a ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0≤ -a-1 by omega) (show 0≤ -a+1 by omega)]
  · have : 1 ≤ a := by omega
    nlinarith [mul_nonneg (show 0≤a-1 by omega) (show 0≤a+1 by omega)]

theorem odd_square [Fintype I] (c : I → ℤ) (x : I → Bool) (h : Odd (∑ i, c i)) :
    1 ≤ (signed c x)^2 := by
  apply unit_square
  have parity := (same_parity c x).trans (Int.odd_iff.mp h)
  omega

/-- Linear functional of the supplied second-moment table. For fixed charges each table
entry appears once with integer coefficient cᵢcⱼ. -/
def form {R : Type*} [CommRing R] [Fintype I] (c : I → ℤ) (M : I → I → R) : R :=
  ∑ i, ∑ j, (c i : R)*M i j*(c j : R)

/-- The finite sample space may include arbitrary hidden variables. -/
def moment {R : Type*} [CommRing R] [Fintype S]
    (p : S → R) (obs : S → I → Bool) (i j : I) : R :=
  ∑ s, p s * (sign (obs s i) : R) * (sign (obs s j) : R)

theorem expectation {R : Type*} [CommRing R] [Fintype S] [Fintype I]
    (p : S → R) (obs : S → I → Bool) (c : I → ℤ) :
    form c (moment p obs) = ∑ s, p s * ((signed c (obs s) : ℤ) : R)^2 := by
  let term (i j : I) (s : S) := (c i : R)*(p s*(sign (obs s i):R)*(sign (obs s j):R))*(c j:R)
  have expand (s : S) : (∑ i,∑ j,term i j s) = p s*((signed c (obs s) : ℤ):R)^2 := by
    simp only [signed,Int.cast_sum,Int.cast_mul,sq,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term]
    ring
  calc form c (moment p obs) = ∑ i,∑ j,∑ s,term i j s := by
         simp only [form,moment,term,Finset.mul_sum,Finset.sum_mul]
       _ = ∑ i,∑ s,∑ j,term i j s := by
         apply Finset.sum_congr rfl
         intro i _
         rw [Finset.sum_comm]
       _ = ∑ s,∑ i,∑ j,term i j s := Finset.sum_comm
       _ = _ := Finset.sum_congr rfl (fun s _ => expand s)

theorem valid [Fintype S] [Fintype I] (p : S → ℝ) (obs : S → I → Bool) (c : I → ℤ)
    (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1) (odd : Odd (∑ i,c i)) :
    1 ≤ form c (moment p obs) := by
  rw [expectation,← norm]
  apply Finset.sum_le_sum
  intro s _
  have h : (1:ℝ) ≤ ((signed c (obs s):ℤ):ℝ)^2 := by exact_mod_cast odd_square c (obs s) odd
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (pos s)

private theorem odd_ones (m : ℕ) : Odd (∑ _ : Fin (2*m+1), (1:ℤ)) := by
  refine ⟨m,?_⟩
  simp

theorem clique_value {m : ℕ} (hm : 0<m) :
    form (fun _ => (1:ℤ)) (IsingCovariance.covariance m) = 0 := by
  simpa [form] using IsingCovariance.zero_total_variance hm

/-- A selection can be any collection of measured spins of the same physical state. -/
theorem representatives [Fintype S] (m : ℕ) (p : S → ℝ) (read : S → V → Bool)
    (pick : Fin (2*m+1) → V) (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1) :
    1 ≤ ∑ i,∑ j,moment p read (pick i) (pick j) := by
  simpa [form,moment] using valid p (fun s i => read s (pick i)) (fun _ => 1) pos norm (odd_ones m)

theorem excludes_copies {m : ℕ} (hm : 0<m) [Fintype S] (p : S → ℝ) (read : S → V → Bool)
    (pick : Fin (2*m+1) → V) (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1)
    (copy : ∀ i j,moment p read (pick i) (pick j)=IsingCovariance.covariance m i j) : False := by
  have h := representatives m p read pick pos norm
  simp only [copy, IsingCovariance.zero_total_variance hm] at h
  linarith

/-- A right inverse picks one site per logical label in a copied covariance table. -/
theorem copied_score {m : ℕ} (hm : 0<m) (label : V → Fin (2*m+1)) (pick : Fin (2*m+1) → V)
    (section_ : Function.RightInverse pick label) :
    (∑ i,∑ j,IsingCovariance.covariance m (label (pick i)) (label (pick j)))=0 := by
  have h (i) : label (pick i)=i := section_ i
  simp only [h]
  exact IsingCovariance.zero_total_variance hm


/-- If two charges differ, the nontrivial cut at one of their levels supplies
at least 2(N−1) units to the ordered squared-difference sum. -/
theorem nonconstant_passes {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ)
    {a b : Fin (2*m+1)} (different : c a ≠ c b) : 1 ≤ form c (IsingCovariance.covariance m) := by
  let lo (i : Fin (2*m+1)) : ℝ := if c i=c a then 1 else 0
  let hi (i : Fin (2*m+1)) : ℝ := if c i=c a then 0 else 1
  have lo_pos (i) : 0 ≤ lo i := by dsimp [lo]; split <;> norm_num
  have hi_pos (i) : 0 ≤ hi i := by dsimp [hi]; split <;> norm_num
  have lo_one : 1 ≤ ∑ i,lo i := by
    simpa [lo] using Finset.single_le_sum (f := lo) (fun i _ => lo_pos i) (Finset.mem_univ a)
  have hi_one : 1 ≤ ∑ i,hi i := by
    simpa [hi,different.symm] using Finset.single_le_sum (f := hi) (fun i _ => hi_pos i) (Finset.mem_univ b)
  have add : (∑ i,lo i)+(∑ i,hi i)=2*(m:ℝ)+1 := by
    rw [← Finset.sum_add_distrib]
    have each (i) : lo i+hi i=1 := by dsimp [lo,hi]; split <;> norm_num
    simp [each]
  have product : 2*(m:ℝ) ≤ (∑ i,lo i)*(∑ i,hi i) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo_one) (sub_nonneg.mpr hi_one)]
  have gap (i j) (h : c i≠c j) : (1:ℝ) ≤ ((c i:ℝ)-(c j:ℝ))^2 := by
    exact_mod_cast unit_square (sub_ne_zero.mpr h)
  have crossing (i j) : lo i*hi j + hi i*lo j ≤ ((c i:ℝ)-(c j:ℝ))^2 := by
    by_cases ei : c i=c a <;> by_cases ej : c j=c a <;> simp [lo,hi,ei,ej]
    · simpa [ei] using gap i j (by omega)
    · simpa [ej] using gap i j (by omega)
    · exact sq_nonneg _
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => crossing i j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at total
  have identity := IsingCovariance.covariance_identity hm (fun i => (c i:ℝ))
  change 4*(m:ℝ)*form c (IsingCovariance.covariance m) = _ at identity
  have pos : 0 < (4*(m:ℝ)) := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one, identity]
  nlinarith only [product,total]

theorem constant_value {m : ℕ} (hm : 0<m) (k : ℤ) :
    form (fun _ => k) (IsingCovariance.covariance m)=0 := by
  have id := IsingCovariance.covariance_identity hm (fun _ => (k:ℝ))
  simp only [sub_self,zero_pow (by decide : 2≠0), Finset.sum_const_zero] at id
  exact (mul_eq_zero.mp id).resolve_left (by positivity)

/-- On this PSD table the only integer-charge direction with score below one is constant. -/
theorem clique_below_iff {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ) :
    form c (IsingCovariance.covariance m)<1 ↔ ∃ k, ∀ i,c i=k := by
  constructor
  · intro h
    refine ⟨c 0,fun i => ?_⟩
    by_contra different
    exact (not_le_of_gt h) (nonconstant_passes hm c different)
  · rintro ⟨k,h⟩
    have eq : c=fun _ => k := funext h
    rw [eq,constant_value hm]; norm_num

theorem full_support {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ) (odd : Odd (∑ i,c i))
    (bad : form c (IsingCovariance.covariance m)<1) : ∀ i,c i≠0 := by
  obtain ⟨k,h⟩ := (clique_below_iff hm c).1 bad
  intro i zero
  have hk : k=0 := (h i).symm.trans zero
  have allzero (j) : c j=0 := (h j).trans hk
  simp [allzero] at odd

end PhysicalPnp.IsingParityWitness
