import PhysicalPnp.SignedCutSpindle

/-! Exact unrestricted fractional congestion of the unit spindle.
Every demand has graph distance two. The construction sends a rim demand equally
through the two hubs and sends the hub demand equally through all rim vertices.
The lower bound covers every real flow satisfying vertex conservation. -/
namespace PhysicalPnp.SignedCutSpindle

open SignedCutMultiflow (Flow divergence delta cross)

private theorem next_ne {n : ℕ} (hn : 2≤n) (i : Fin n) : finRotate n i≠i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    intro h
    have val := congrArg Fin.val h
    rw [coe_finRotate] at val
    split at val
    · rename_i last
      subst i
      simp only [Fin.val_last] at val
      omega
    · omega

/-- Height +1 at the source and −1 at the sink. The two are on the same side of the
spoke bipartition, so every spoke spans at most one unit of height. -/
private def height (d : Demand n) : Vertex n → ℝ
  | .inl b => match d with | none => if b then -1 else 1 | some _ => 0
  | .inr k => match d with | none => 0 | some i => delta k i-delta k (finRotate n i)

private theorem span {n : ℕ} (d : Demand n) (e : Spoke n) :
    |height d ((network n).tail e)-height d ((network n).head e)|≤1 := by
  cases d <;> simp only [network,height,delta] <;> split_ifs <;> norm_num

theorem two_steps {n : ℕ} (hn : 2≤n) (F : Flow (network n)) (d : Demand n) :
    (2:ℝ)≤∑ e,|F.value d e| := by
  have ends : |height d ((network n).source d)-height d ((network n).sink d)|=2 := by
    cases d with
    | none => norm_num [height,network]
    | some i => norm_num [height,network,delta,next_ne hn i,(next_ne hn i).symm]
  rw [← ends]
  apply (SignedCutMultiflow.potential_bound F d (height d)).trans
  apply Finset.sum_le_sum
  intro e _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (span d e) (abs_nonneg (F.value d e))

theorem congestion_lower {n : ℕ} (hn : 2≤n) (F : Flow (network n)) (C : ℝ) (fits : ∀ e,F.load e≤C) :
    1+1/(n:ℝ)≤C := by
  have low := Finset.sum_le_sum (s := Finset.univ) (fun d _ => two_steps hn F d)
  rw [Finset.sum_comm] at low
  have cap : (∑ _ : Demand n,(2:ℝ)) ≤ ∑ _ : Spoke n,C :=
    low.trans (Finset.sum_le_sum (fun e _ => fits e))
  simp [Spoke,Demand,Fintype.card_prod] at cap
  have positive : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc 1+1/(n:ℝ)=((n:ℝ)+1)/n := by field_simp
       _ ≤ C := (div_le_iff₀ positive).2 (by nlinarith only [cap])

/-- Explicit values over any field, in particular exact executable rational currents.
The orientation of every spoke is hub to rim. -/
def current {K : Type*} [Field K] : Demand n → Spoke n → K
  | none,(b,_) => if b then -(1/(n:K)) else 1/(n:K)
  | some i,(_,j) => ((if j=finRotate n i then 1 else 0)-(if j=i then 1 else 0))/2

private theorem hub_div (f : Spoke n → ℝ) (b : Bool) :
    divergence (network n) f (.inl b) = ∑ i,f (b,i) := by
  cases b <;> simp [divergence,network,delta,Fintype.sum_prod_type,Fintype.sum_bool,ite_mul]

private theorem rim_div (f : Spoke n → ℝ) (i : Fin n) :
    divergence (network n) f (.inr i) = -(f (true,i)+f (false,i)) := by
  simp [divergence,network,delta,Fintype.sum_prod_type,Fintype.sum_bool,ite_mul]

theorem balanced_current {n : ℕ} (hn : 0<n) (d : Demand n) (v : Vertex n) :
    divergence (network n) (current (K := ℝ) d) v =
      delta v ((network n).source d)-delta v ((network n).sink d) := by
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  cases d with
  | none =>
    rcases v with h|i
    · rw [hub_div]; cases h <;> simp [current,delta,network,nz]
    · rw [rim_div]; simp [current,delta,network]
  | some j =>
    rcases v with h|i
    · rw [hub_div]; simp only [current,← Finset.sum_div,Finset.sum_sub_distrib]; simp [network,delta]
    · rw [rim_div]; simp only [current,network,delta,Sum.inr.injEq]; ring

noncomputable def routing {n : ℕ} (hn : 0<n) : Flow (network n) :=
  ⟨current,balanced_current hn⟩

theorem spoke_load {n : ℕ} (hn : 2≤n) (e : Spoke n) : (routing (by omega : 0<n)).load e=1+1/(n:ℝ) := by
  obtain ⟨h,k⟩ := e
  have rim (i : Fin n) : |current (K := ℝ) (some i) (h,k)| =
      ((if k=finRotate n i then (1:ℝ) else 0)+(if k=i then 1 else 0))/2 := by
    have sep := next_ne hn i
    by_cases a : k=finRotate n i
    · have b : k≠i := fun eq => sep (a.symm.trans eq)
      simp only [current,if_pos a,if_neg b]; norm_num
    · by_cases b : k=i
      · simp only [current,if_neg a,if_pos b]; norm_num
      · simp only [current,if_neg a,if_neg b]; norm_num
  have hubs : |current (K := ℝ) (none : Demand n) (h,k)|=1/(n:ℝ) := by
    cases h <;> simp [current,abs_of_nonneg]
  change (∑ d : Demand n,|current (K := ℝ) d (h,k)|)=_
  rw [Fintype.sum_option,hubs]
  simp only [rim,← Finset.sum_div,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate n) (fun i => if k=i then (1:ℝ) else 0)]
  simp
  ring

theorem routable_iff {n : ℕ} (hn : 2≤n) (C : ℝ) :
    (∃ F : Flow (network n),∀ e,F.load e≤C) ↔ 1+1/(n:ℝ)≤C := by
  refine ⟨fun ⟨F,fit⟩ => congestion_lower hn F C fit,fun lo => ⟨routing (by omega),fun e => ?_⟩⟩
  rw [spoke_load hn]
  exact lo

theorem no_unit_routing {n : ℕ} (hn : 2≤n) : ¬∃ F : Flow (network n),∀ e,F.load e≤1 := by
  rw [routable_iff hn]
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pos := one_div_pos.mpr nr
  linarith


/-- A single rim vertex saturates a nonzero cut in every ordinary spindle. -/
def singleton (k : Fin n) : Vertex n → Bool
  | .inl _ => false
  | .inr i => decide (i=k)

theorem singleton_cut {n : ℕ} (hn : 2≤n) (k : Fin n) :
    capacity (singleton k)=2 ∧ demand (singleton k)=2 := by
  have mark (i : Fin n) : cross false (singleton k (.inr i)) = if i=k then 1 else 0 := by
    by_cases h : i=k <;> simp [singleton,cross,h]
  have pair (i : Fin n) : cross (singleton k (.inr i)) (singleton k (.inr (finRotate n i))) =
      (if i=k then 1 else 0)+(if finRotate n i=k then 1 else 0) := by
    by_cases a : i=k
    · have b : finRotate n i≠k := fun eq => next_ne hn i (eq.trans a.symm)
      simp only [singleton,decide_eq_true a,decide_eq_false b,if_pos a,if_neg b]; rfl
    · by_cases b : finRotate n i=k
      · simp only [singleton,decide_eq_false a,decide_eq_true b,if_neg a,if_pos b]; rfl
      · simp only [singleton,decide_eq_false a,decide_eq_false b,if_neg a,if_neg b]; rfl
  constructor
  · rw [capacity,Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ i,cross false (singleton k (.inr i)))+(∑ i,cross false (singleton k (.inr i)))=2
    simp [mark]
  · rw [demand_eq]
    change 0+(∑ i,cross (singleton k (.inr i)) (singleton k (.inr (finRotate n i))))=2
    simp only [zero_add,pair,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun i => if i=k then (1:ℕ) else 0)]
    simp

def cutFits (n : ℕ) (C : ℝ) := ∀ x : Vertex n→Bool,(demand x:ℝ)≤C*(capacity x:ℝ)

theorem routing_cutFits {n : ℕ} (F : Flow (network n)) (C : ℝ) (fits : ∀ e,F.load e≤C) : cutFits n C := by
  intro x
  have sum := SignedCutMultiflow.cut_sound F (fun _ => C) fits x
  simpa only [demand,capacity,Nat.cast_sum,← Finset.sum_mul,mul_comm C] using sum

theorem odd_cut_scale {n : ℕ} (hn : 2≤n) (odd : Odd n) (C : ℝ) : cutFits n C ↔ 1≤C := by
  constructor
  · intro h
    let k : Fin n := ⟨0,by omega⟩
    have bound := h (singleton k)
    rw [(singleton_cut hn k).1,(singleton_cut hn k).2] at bound
    norm_num1 at bound
    linarith only [bound]
  · intro h x
    have bound : (demand x:ℝ) ≤ capacity x := by exact_mod_cast odd_cuts odd x
    exact bound.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (show 0≤(capacity x:ℝ) by positivity))

theorem even_cut_scale {n : ℕ} (hn : 2≤n) (even : Even n) (C : ℝ) :
    cutFits n C ↔ 1+1/(n:ℝ)≤C := by
  constructor
  · intro h
    have bound := h (alternating n)
    rw [(even_gain even).1,(even_gain even).2,Nat.cast_add,Nat.cast_one] at bound
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    calc 1+1/(n:ℝ) = ((n:ℝ)+1)/n := by field_simp
         _ ≤ C := (div_le_iff₀ pos).2 bound
  · intro h
    obtain ⟨F,hF⟩ := (routable_iff hn C).2 h
    exact routing_cutFits F C hF

end PhysicalPnp.SignedCutSpindle
