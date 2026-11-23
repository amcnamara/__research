import PhysicalPnp.GibbsSingleSpin

/-! Last site updates in a prescribed finite schedule. Disjoint forbidden
patterns admit a product upper bound for every initial configuration, even
when each conditional coin depends on the entire current configuration. -/
namespace PhysicalPnp.GibbsLastUpdate

noncomputable section

variable {V J : Type*} [DecidableEq V]
abbrev Spins (V : Type*) := V → Bool

structure Coins (V : Type*) where
  prob : V → Spins V → Bool → ℝ
  nonneg : ∀ i x b,0≤prob i x b
  normalized : ∀ i x,∑ b,prob i x b=1

def one (K : Coins V) (i : V) (f : Spins V → ℝ) (x : Spins V) :=
  ∑ b : Bool,K.prob i x b*f (Function.update x i b)

def run (K : Coins V) : List V → (Spins V → ℝ) → Spins V → ℝ
  | [],f => f
  | i::ls,f => one K i (run K ls f)

theorem one_mono (K : Coins V) (i : V) {f g : Spins V → ℝ} (h : ∀ y,f y≤g y) (x : Spins V) :
    one K i f x≤one K i g x :=
  Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h _) (K.nonneg i x b))

theorem run_mono (K : Coins V) (ls : List V) {f g : Spins V → ℝ} (h : ∀ y,f y≤g y) (x : Spins V) :
    run K ls f x≤run K ls g x := by
  induction ls generalizing x with
  | nil => exact h x
  | cons i ls ih => exact one_mono K i ih x

@[simp] theorem one_const (K : Coins V) (i : V) (c : ℝ) (x : Spins V) :
    one K i (fun _ => c) x=c := by simp only [one,← Finset.sum_mul,K.normalized,one_mul]

@[simp] theorem run_const (K : Coins V) (ls : List V) (c : ℝ) (x : Spins V) :
    run K ls (fun _ => c) x=c := by induction ls generalizing x with
                                      | nil => rfl
                                      | cons i ls ih => simp [run,funext ih]

theorem run_append (K : Coins V) (ls rs : List V) (f : Spins V → ℝ) (x : Spins V) :
    run K (ls++rs) f x=run K ls (run K rs f) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons i ls ih => simp only [List.cons_append,run,funext ih]

private def fits (S U : Finset V) (wanted x : Spins V) := ∀ v∈S,v∉U → x v=wanted v

private def factor (η : ℝ) (S U : Finset V) (wanted x : Spins V) := by
  classical
  exact if fits S U wanted x then 1-η^(S∩U).card else 1

private theorem factor_nonneg {η : ℝ} (lo : 0≤η) (hi : η≤1) (S U : Finset V) (w x : Spins V) :
    0≤factor η S U w x := by
  unfold factor
  split
  · exact sub_nonneg.mpr (pow_le_one₀ lo hi)
  · norm_num

private theorem ignored (η : ℝ) (S U : Finset V) (w x : Spins V) (v : V) (b : Bool)
    (away : v∉S ∨ v∈U) : factor η S U w (Function.update x v b)=factor η S (insert v U) w x := by
  have eq : S∩insert v U=S∩U := by
    ext k; by_cases h : k=v
    · subst k; rcases away with a|a <;> simp [a]
    · simp [h]
  have same : fits S U w (Function.update x v b) ↔ fits S (insert v U) w x := by
    constructor
    · intro good k inside unseen
      have ne : k≠v := fun e => unseen (e ▸ Finset.mem_insert_self ..)
      simpa [Function.update_of_ne ne] using good k inside (fun e => unseen (Finset.mem_insert_of_mem e))
    · intro good k inside unseen
      have ne : k≠v := by
        rintro rfl; rcases away with a|a <;> contradiction
      simpa [Function.update_of_ne ne] using good k inside (by simp [ne,unseen])
  by_cases h : fits S (insert v U) w x
  · simp only [factor,if_pos h,if_pos (same.mpr h),eq]
  · simp only [factor,if_neg h,if_neg (fun z => h (same.mp z)),eq]

private theorem observed {S U : Finset V} {v : V} (inside : v∈S) (newSite : v∉U) (w x : Spins V) (b : Bool) :
    fits S U w (Function.update x v b) ↔ fits S (insert v U) w x ∧ b=w v := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h v inside newSite⟩
    intro k member unseen
    have ne : k ≠ v := fun e => unseen (e ▸ Finset.mem_insert_self ..)
    simpa [Function.update_of_ne ne] using h k member (fun e => unseen (Finset.mem_insert_of_mem e))
  · rintro ⟨h,rfl⟩ k member unseen
    by_cases eq : k=v
    · subst k; simp
    · simpa [Function.update_of_ne eq] using h k member (by simp [eq,unseen])

private theorem one_factor (K : Coins V) {η : ℝ} (lo : 0≤η) (minor : ∀ i x b,η≤K.prob i x b)
    (S U : Finset V) (w x : Spins V) (v : V) :
    one K v (factor η S U w) x≤factor η S (insert v U) w x := by
  by_cases away : v∉S ∨ v∈U
  · simp only [one,ignored η S U w x v _ away,← Finset.sum_mul,K.normalized,one_mul,le_refl]
  push_neg at away
  obtain ⟨ins,newSite⟩ := away
  have add : S∩insert v U=insert v (S∩U) := by ext i; by_cases eq : i=v <;> simp [eq,ins]
  have count : (S∩insert v U).card=(S∩U).card+1 := by rw [add,Finset.card_insert_of_not_mem (by simp [newSite])]
  by_cases ready : fits S (insert v U) w x
  · have probability (b : Bool) : factor η S U w (Function.update x v b) =
        1 - (if b=w v then η^(S∩U).card else 0) := by
      simp only [factor,observed ins newSite,ready,true_and]
      split <;> simp_all
    unfold one
    simp_rw [probability]
    simp only [mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_sub_distrib,K.normalized,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,factor,ready,count,pow_succ,sub_le_sub_iff_left]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (minor v x (w v)) (pow_nonneg lo (S∩U).card)
  · have nope (b : Bool) : ¬fits S U w (Function.update x v b) := fun h => ready ((observed ins newSite w x b).mp h).1
    simp only [one,factor,if_neg (nope _),if_neg ready,mul_one,K.normalized,le_refl]

private def product (η : ℝ) (S : J → Finset V) (w : J → Spins V) (B : Finset J) (U : Finset V) (x : Spins V) :=
  ∏ j ∈ B,factor η (S j) U (w j) x

private theorem widen (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤K.prob i x b)
    (S : J → Finset V) (w : J → Spins V) (B : Finset J) (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b))
    (U : Finset V) (v : V) (x : Spins V) :
    one K v (product η S w B U) x≤product η S w B (insert v U) x := by
  classical
  by_cases interesting : ∃ j∈B,v∈S j
  · obtain ⟨j,member,inside⟩ := interesting
    let other := ∏ k ∈ B.erase j,factor η (S k) (insert v U) (w k) x
    have flatten (b : Bool) : product η S w B U (Function.update x v b)=factor η (S j) U (w j) (Function.update x v b)*other := by
      rw [product,← Finset.mul_prod_erase _ _ member]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
      exact ignored η _ U _ x v b (.inl (fun hit => Finset.disjoint_left.mp (sep k mem j member ne) hit inside))
    have rhs : product η S w B (insert v U) x=factor η (S j) (insert v U) (w j) x*other :=
      (Finset.mul_prod_erase _ _ member).symm
    rw [rhs]
    simp only [one,flatten,← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (one_factor K lo minor (S j) U (w j) x v)
      (Finset.prod_nonneg (fun k _ => factor_nonneg lo hi ..))
  · push_neg at interesting
    have flatten (b : Bool) : product η S w B U (Function.update x v b)=product η S w B (insert v U) x :=
      Finset.prod_congr rfl (fun k hk => ignored η _ U _ x v b (.inl (interesting k hk)))
    simp only [one,flatten,← Finset.sum_mul,K.normalized,one_mul,le_refl]

def Forbids (goal : Spins V → Prop) (S : J → Finset V) (w : J → Spins V) (B : Finset J) :=
  ∀ x,goal x → ∀ j∈B,¬∀ v∈S j,x v=w j v

private theorem base (η : ℝ) (lo : 0≤η) (hi : η≤1) (S : J → Finset V) (w : J → Spins V) (B : Finset J)
    (goal : Spins V → Prop) [DecidablePred goal] (forbidden : Forbids goal S w B) (x : Spins V) :
    GibbsBarrier.mark goal x≤product η S w B ∅ x := by
  by_cases h : goal x
  · have missing (j : J) (member : j∈B) : ¬fits (S j) ∅ (w j) x := by simpa [fits] using forbidden x h j member
    have full : product η S w B ∅ x=1 := Finset.prod_eq_one (fun j hj => by simp [factor,missing j hj])
    simp [GibbsBarrier.mark,h,full]
  · simpa only [GibbsBarrier.mark,if_neg h] using Finset.prod_nonneg (s:=B) (fun j _ => factor_nonneg lo hi (S j) ∅ (w j) x)

private theorem endBound (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤K.prob i x b)
    (S : J → Finset V) (w : J → Spins V) (B : Finset J) (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b))
    (goal : Spins V → Prop) [DecidablePred goal] (forbidden : Forbids goal S w B) (ls : List V) (x : Spins V) :
    run K ls (GibbsBarrier.mark goal) x ≤ product η S w B ls.toFinset x := by
  induction ls generalizing x with
  | nil => exact base η lo hi S w B goal forbidden x
  | cons i ls ih => simpa only [run,List.toFinset_cons] using (one_mono K i ih x).trans (widen K lo hi minor S w B sep ls.toFinset i x)

/-- Only each site's last occurrence matters. Earlier updates, intervening
exterior updates and the initial configuration are arbitrary. -/
theorem covered (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤K.prob i x b)
    (S : J → Finset V) (w : J → Spins V) (B : Finset J) (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b))
    (goal : Spins V → Prop) [DecidablePred goal] (forbidden : Forbids goal S w B) (ls : List V)
    (complete : ∀ j∈B,S j⊆ls.toFinset) (x : Spins V) :
    run K ls (GibbsBarrier.mark goal) x ≤ ∏ j∈B,(1-η^(S j).card) := by
  apply (endBound K lo hi minor S w B sep goal forbidden ls x).trans_eq
  apply Finset.prod_congr rfl
  intro j hj
  have subset := complete j hj
  have ready : fits (S j) ls.toFinset (w j) x := fun v hv no => (no (subset hv)).elim
  simp [factor,ready,Finset.inter_eq_left.mpr subset]

/-- First arrival through the entire public schedule, including time zero. -/
def ever (K : Coins V) (goal : Spins V → Prop) [DecidablePred goal] : List V → Spins V → ℝ
  | [],x => GibbsBarrier.mark goal x
  | i::rs,x => if goal x then 1 else one K i (ever K goal rs) x

theorem ever_nonneg (K : Coins V) (goal : Spins V → Prop) [DecidablePred goal] (ls : List V) (x : Spins V) : 0≤ever K goal ls x := by
  induction ls generalizing x with
  | nil => by_cases h : goal x <;> simp [ever,GibbsBarrier.mark,h]
  | cons i ls ih =>
    by_cases h : goal x
    · simp [ever,h]
    simpa [ever,h,one,Fintype.sum_bool] using Finset.sum_nonneg (s:=Finset.univ)
      (fun b _ => mul_nonneg (K.nonneg i x b) (ih (Function.update x i b)))

theorem initial_hit (K : Coins V) (goal : Spins V → Prop) [DecidablePred goal] (ls : List V) (x : Spins V)
    (yes : goal x) : ever K goal ls x=1 := by cases ls <;> simp [ever,GibbsBarrier.mark,yes]

theorem run_add_fun (K : Coins V) (ls : List V) (f g : Spins V → ℝ) (x : Spins V) :
    run K ls (fun s => f s+g s) x=run K ls f x+run K ls g x := by
  induction ls generalizing x with
  | nil => rfl
  | cons i ls ih => simp only [run,one,ih,mul_add,Finset.sum_add_distrib]

private theorem ever_split (K : Coins V) (goal : Spins V → Prop) [DecidablePred goal] (i : V) (tail : List V) (x : Spins V) :
    ever K goal (i::tail) x ≤ GibbsBarrier.mark goal x + one K i (ever K goal tail) x := by
  by_cases yes : goal x
  · simp only [ever,if_pos yes,GibbsBarrier.mark,le_add_iff_nonneg_right]
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (K.nonneg i x b) (ever_nonneg K goal tail _))
  · simp [ever,yes,GibbsBarrier.mark]

/-- After an arbitrary complete prefix, count first arrival throughout any
remaining schedule. The state before the prefix may have any distribution. -/
theorem after_cover (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤K.prob i x b)
    (S : J → Finset V) (w : J → Spins V) (B : Finset J) (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b))
    (goal : Spins V → Prop) [DecidablePred goal] (forbidden : Forbids goal S w B) (initialSweep tail : List V)
    (complete : ∀ j∈B,S j⊆initialSweep.toFinset) (x : Spins V) :
    run K initialSweep (ever K goal tail) x ≤ (tail.length+1 : ℝ)*(∏ j∈B,(1-η^(S j).card)) := by
  induction tail generalizing initialSweep with
  | nil => simpa [ever] using covered K lo hi minor S w B sep goal forbidden initialSweep complete x
  | cons i tail ih =>
    have pre := covered K lo hi minor S w B sep goal forbidden initialSweep complete x
    have next := ih (initialSweep++[i]) (fun j hj v hv => by simp [show v∈initialSweep from List.mem_toFinset.mp (complete j hj hv)])
    have bound := run_mono K initialSweep (ever_split K goal i tail) x
    rw [run_add_fun] at bound
    have append : run K initialSweep (one K i (ever K goal tail)) x = run K (initialSweep++[i]) (ever K goal tail) x := by
      rw [run_append]; rfl
    rw [append] at bound
    apply bound.trans
    calc
      _ ≤ _ := add_le_add pre next
      _ = _ := by simp only [List.length_cons,Nat.cast_succ]; ring

private theorem safe_prefix (K : Coins V) (goal : Spins V → Prop) [DecidablePred goal] (guard : Finset V)
    (start : Spins V) (blocked : ∀ y,(∀ i∈guard,y i=start i) → ¬goal y) (initialSweep tail : List V)
    (untouched : ∀ v∈initialSweep,v∉guard) (x : Spins V) (same : ∀ i∈guard,x i=start i) :
    ever K goal (initialSweep++tail) x = run K initialSweep (ever K goal tail) x := by
  induction initialSweep generalizing x with
  | nil => rfl
  | cons i ls ih =>
    have safe := blocked x same
    simp only [List.cons_append,ever,if_neg safe,run,one]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply ih (fun v hv => untouched v (List.mem_cons_of_mem i hv))
    intro j hj
    have diff : j≠i := fun eq => untouched i (by simp) (eq ▸ hj)
    simpa [Function.update_of_ne diff] using same j hj

/-- A known reference cannot hit the target while its guard is untouched.
Covering the defect blocks first bounds first arrival over the whole run. -/
theorem from_guarded_start (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤K.prob i x b)
    (S : J → Finset V) (w : J → Spins V) (B : Finset J) (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b))
    (goal : Spins V → Prop) [DecidablePred goal] (forbidden : Forbids goal S w B) (guard : Finset V)
    (start : Spins V) (blocked : ∀ y,(∀ i∈guard,y i=start i) → ¬goal y) (initialSweep tail : List V)
    (untouched : ∀ v∈initialSweep,v∉guard) (complete : ∀ j∈B,S j⊆initialSweep.toFinset) :
    ever K goal (initialSweep++tail) start ≤ (tail.length+1 : ℝ)*∏ j∈B,(1-η^(S j).card) := by
  rw [safe_prefix K goal guard start blocked initialSweep tail untouched start (fun _ _ => rfl)]
  exact after_cover K lo hi minor S w B sep goal forbidden initialSweep tail complete start

end
end PhysicalPnp.GibbsLastUpdate
