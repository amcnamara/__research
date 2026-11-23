import PhysicalPnp.IsingMarginals

/-! A consistent family of all proper spin marginals that additionally
passes every real linear covariance test and misses the global integer energy. -/

namespace PhysicalPnp.IsingCovariance

open IsingMarginals

def blend (m : ℕ) : ℚ := (2*m-1:ℚ)/(2*m)

def fair (a b : ℕ) := (1/2:ℚ)^(a+b)

def table (m a b : ℕ) := blend m*mass m a b+(1-blend m)*fair a b

theorem blend_mem {m : ℕ} (hm : 0<m) : blend m ∈ Set.Icc (0:ℚ) 1 := by
  have h : (1:ℚ)≤m := by exact_mod_cast hm
  have p : 0<2*(m:ℚ) := by linarith
  exact ⟨div_nonneg (by linarith) p.le,(div_le_one p).mpr (by linarith)⟩

theorem table_nonneg {m : ℕ} (hm : 0<m) (a b : ℕ) : 0≤table m a b :=
  add_nonneg (mul_nonneg (blend_mem hm).1 (mass_nonneg m a b))
    (mul_nonneg (sub_nonneg.mpr (blend_mem hm).2) (pow_nonneg (by norm_num) _))

theorem table_split (m a b : ℕ) (room : a+b<2*m) :
    table m (a+1) b + table m a (b+1) = table m a b := by
  have coin : fair (a+1) b+fair a (b+1)=fair a b := by
    simp only [fair,show a+1+b=a+b+1 by omega,← Nat.add_assoc a b 1,pow_succ]
    ring
  have urn := split m a b room
  simp only [table]
  linear_combination (blend m)*urn + (1-blend m)*coin

theorem all_restrictions {V : Type*} [DecidableEq V] (m : ℕ) (sites : List V) (ones zeros : Finset V)
    (distinct : sites.Nodup) (fresh : ∀ i ∈ sites, i∉ones ∧ i∉zeros)
    (fits : ones.card+zeros.card+sites.length ≤ 2*m) :
    extensionsOf (table m) ones zeros sites = table m ones.card zeros.card :=
  restrict_of _ _ (table_split m) sites _ _ distinct fresh fits

theorem normalized {V : Type*} [DecidableEq V] (m : ℕ) (sites : List V)
    (distinct : sites.Nodup) (fits : sites.length ≤ 2*m) :
    extensionsOf (table m) ∅ ∅ sites = 1 := by
  rw [all_restrictions m sites _ _ distinct (by simp) (by simpa using fits)]
  simp [table,mass,fair]

theorem fair_site {m : ℕ} (hm : 0<m) : table m 1 0=1/2 ∧ table m 0 1=1/2 := by
  have nonzero : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  constructor <;> norm_num [table,mass,fair,Nat.descFactorial_one] <;> field_simp <;> ring

def pairAgreement (m : ℕ) := table m 2 0+table m 0 2

theorem pair_value {m : ℕ} (hm : 0<m) : pairAgreement m = (2*m-1:ℚ)/(4*m) := by
  have h : (1:ℚ)≤m := by exact_mod_cast hm
  have mne : (m:ℚ)≠0 := by linarith
  have dne : 2*(m:ℚ)-1≠0 := by linarith
  have eq : pairAgreement m = blend m*agreement m+(1-blend m)/2 := by
    simp only [pairAgreement,table,agreement,fair]
    norm_num
    ring
  rw [eq,agreement_eq m hm,blend]
  field_simp [mne,dne]
  ring

/-- The product of two ±1 spins is +1 when their signs agree and -1 otherwise. -/
theorem pair_moment {m : ℕ} (hm : 0<m) : 2*pairAgreement m-1 = -1/(2*m) := by
  rw [pair_value hm]
  field_simp [show (m:ℚ)≠0 by exact_mod_cast hm.ne']
  ring

def covariance (m : ℕ) (i j : Fin (2*m+1)) : ℝ :=
  if i=j then 1 else (2*pairAgreement m-1:ℚ)

private theorem cov_value {m : ℕ} (hm : 0<m) (i j : Fin (2*m+1)) :
    covariance m i j = (if i=j then 1+1/(2*(m:ℝ)) else 0)-1/(2*m) := by
  by_cases eq : i=j
  · simp [covariance,eq]
  · simp [covariance,eq,pair_moment hm]
    ring

/-- The complete second-moment matrix is positive semidefinite on arbitrary
real test vectors. The proof expresses its quadratic form as a sum of squares. -/
theorem covariance_identity {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℝ) :
    (4*(m:ℝ))*(∑ i, ∑ j, c i*covariance m i j*c j) = ∑ i, ∑ j, (c i-c j)^2 := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  let X := Fin (2*m+1)
  have row (i : X) : (∑ j, c i*covariance m i j*c j) =
      (1+1/(2*m))*(c i)^2-(1/(2*m))*c i*∑ j, c j := by
    simp only [cov_value hm,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,ite_mul,mul_zero,zero_mul]
    simp [← Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc,sq]
    left
    rw [← Finset.sum_mul]
    ring
  have expand (i j : X) : (c i-c j)^2=(c i)^2+(c j)^2-2*c i*c j := by ring
  simp only [row,expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  push_cast
  field_simp
  ring

theorem covariance_psd {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℝ) :
    0≤∑ i, ∑ j, c i*covariance m i j*c j := by
  have nonneg : 0≤∑ i, ∑ j, (c i-c j)^2 := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← covariance_identity hm] at nonneg
  exact nonneg_of_mul_nonneg_right nonneg (by exact_mod_cast (show 0<4*m by omega) : 0<4*(m:ℝ))

theorem zero_total_variance {m : ℕ} (hm : 0<m) : (∑ i, ∑ j, covariance m i j)=0 := by
  have eq := covariance_identity hm (fun _ => 1)
  simp only [one_mul,mul_one,sub_self,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (show 4*m≠0 by omega))

/-- Four parallel copies per unordered pair put the spurious relaxation
value exactly on an integer, one below the attainable ground energy. -/
theorem integer_gap {m : ℕ} (hm : 0<m) :
    2*((Finset.univ : Finset (Fin (2*m+1))).offDiag.card:ℚ)*pairAgreement m = 4*(m:ℚ)^2-1 ∧
    (∀ s : Fin (2*m+1) → Bool, 4*m^2 ≤ 2*energy s) ∧ 2*energy (balanced m)=4*m^2 := by
  refine ⟨?_,fun s => ?_,?_⟩
  · rw [pair_value hm,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by nlinarith : 2*m+1 ≤ (2*m+1)*(2*m+1))]
    push_cast
    field_simp [show (m:ℚ)≠0 by exact_mod_cast hm.ne']
    ring
  · have bound := ground_lower m s
    omega
  · rw [ground_attained]
    ring

theorem no_global_law {m : ℕ} (hm : 0<m) (p : (Fin (2*m+1) → Bool) → ℚ)
    (prob : ∀ s, 0≤p s) (norm : ∑ s, p s=1)
    (agree : ∀ i j : Fin (2*m+1), i≠j → (∑ s, if s i=s j then p s else 0)=pairAgreement m) : False := by
  have lower := global_agreement_bound m p prob norm _ agree
  have gap := (integer_gap hm).1
  linarith only [lower,gap]

end PhysicalPnp.IsingCovariance
