import PhysicalPnp.RandomScanLaws

/-! To reach a target for the first time, a trajectory must make an entry
from outside the target. A starting law dominated by a common unnormalized
subinvariant weight pays at most the sum of the incoming boundary flows.
The transition kernels may vary on any predetermined finite schedule. -/
namespace PhysicalPnp.DetectorPlacementGateway

open GibbsBarrier (Kernel average mass mark Subinvariant)
open scoped BigOperators
open private mark_mem average_nonneg average_le_one from PhysicalPnp.GibbsBarrier

noncomputable section
variable {A : Type*} [Fintype A]

/-- Every possible entrance from outside the target begins in B. Inserting
extra states in B is permitted and can weaken the weight bound. -/
def Boundary (K : Kernel A) (goal : A→Prop) (B : Finset A) : Prop :=
  ∀x y,¬goal x → goal y → 0<K.prob x y → x∈B

/-- Kernels are listed in chronological order. At time zero the target
already counts as hit. -/
def scheduled (goal : A→Prop) [DecidablePred goal] : List (Kernel A) → A → ℝ
  | [],x => mark goal x
  | K::ks,x => if goal x then 1 else average K (scheduled goal ks) x

theorem fixed (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (t : ℕ) :
    scheduled goal (List.replicate t K)=GibbsBarrier.hit K goal t := by
  induction t with
  | zero=>rfl
  | succ t ih=>funext x; simp only [List.replicate_succ,scheduled,GibbsBarrier.hit,ih]

theorem scheduled_mem (goal : A→Prop) [DecidablePred goal] (ks : List (Kernel A)) (x : A) :
    0≤scheduled goal ks x ∧ scheduled goal ks x≤1 := by
  induction ks generalizing x with
  | nil=>exact mark_mem ..
  | cons K ks ih=>
    by_cases h : goal x
    · simp [scheduled,h]
    · simpa only [scheduled,if_neg h] using
        And.intro (average_nonneg K (fun y=>(ih y).1) x) (average_le_one K (fun y=>(ih y).2) x)

private def outside (goal : A→Prop) [DecidablePred goal] (f : A→ℝ) (x : A) :=
  if goal x then 0 else f x

private theorem decomposition (goal : A→Prop) [DecidablePred goal] (ks : List (Kernel A)) :
    scheduled goal ks=fun x=>mark goal x+outside goal (scheduled goal ks) x := by
  funext x
  by_cases h : goal x
  · cases ks <;> simp [scheduled,mark,outside,h]
  · simp [mark,outside,h]

private theorem outside_nonneg (goal : A→Prop) [DecidablePred goal] (ks : List (Kernel A)) (x : A) :
    0≤outside goal (scheduled goal ks) x := by
  by_cases h : goal x <;> simp [outside,h,(scheduled_mem goal ks x).1]

/-- Conditional probability of an entry on this update, set to zero when the
current state is already in the target. -/
def entry (K : Kernel A) (goal : A→Prop) [DecidablePred goal] : A→ℝ :=
  outside goal (average K (mark goal))

def cutFlow (K : Kernel A) (w : A→ℝ) (goal : A→Prop) [DecidablePred goal] (B : Finset A) : ℝ :=
  ∑x∈B,w x*entry K goal x

private theorem entry_off (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (B : Finset A)
    (edges : Boundary K goal B) (x : A) (outsideB : x∉B) : entry K goal x=0 := by
  by_cases h : goal x
  · simp [entry,outside,h]
  · rw [entry,outside,if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : goal y
    · have zero := le_antisymm (le_of_not_gt (fun pos=>outsideB (edges x y h hy pos))) (K.nonneg x y)
      simp [zero]
    · simp [mark,hy]

theorem flow_eq (K : Kernel A) (w : A→ℝ) (goal : A→Prop) [DecidablePred goal] (B : Finset A)
    (edges : Boundary K goal B) : mass w (entry K goal)=cutFlow K w goal B := by
  symm
  apply Finset.sum_subset (Finset.subset_univ B)
  intro x _ outer
  simp [entry_off K goal B edges x outer]

/-- At the first update the boundary flow of the actual initial law is
exact. This also counts entrances into a target containing several states. -/
theorem first_flow (K : Kernel A) (μ : A→ℝ) (goal : A→Prop) [DecidablePred goal]
    (initial : ∀x,goal x→μ x=0) (B : Finset A) (edges : Boundary K goal B) :
    mass μ (GibbsBarrier.hit K goal 1)=cutFlow K μ goal B := by
  rw [←flow_eq K μ goal B edges]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : goal x <;> simp [GibbsBarrier.hit,entry,outside,h,initial]

theorem flow_le (K : Kernel A) (w : A→ℝ) (hw : ∀x,0≤w x) (goal : A→Prop) [DecidablePred goal]
    (B : Finset A) : cutFlow K w goal B ≤ ∑x∈B,w x := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_of_le_one_right (hw x)
  by_cases h : goal x
  · simp [entry,outside,h]
  · simpa [entry,outside,h] using average_le_one K (fun y=>(mark_mem goal y).2) x

private theorem step (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (ks : List (Kernel A)) (x : A) :
    outside goal (scheduled goal (K::ks)) x≤entry K goal x+average K (outside goal (scheduled goal ks)) x := by
  by_cases h : goal x
  · simpa [entry,outside,h] using average_nonneg K (outside_nonneg goal ks) x
  · change (if goal x then 0 else if goal x then 1 else average K (scheduled goal ks) x)≤
      (if goal x then 0 else average K (mark goal) x)+_
    simp only [if_neg h]
    conv_lhs => rw [decomposition goal ks,RandomScanLaws.average_add]

private theorem accumulated (w : A→ℝ) (hw : ∀x,0≤w x) (goal : A→Prop) [DecidablePred goal]
    (B : Finset A) (ks : List (Kernel A))
    (inv : ∀K∈ks,Subinvariant K w) (edges : ∀K∈ks,Boundary K goal B) :
    mass w (outside goal (scheduled goal ks)) ≤ (ks.map (fun K=>cutFlow K w goal B)).sum := by
  induction ks with
  | nil=>
    have zero (x : A) : outside goal (scheduled goal []) x=0 := by by_cases h : goal x <;> simp [outside,scheduled,mark,h]
    simp [mass,zero]
  | cons K ks ih=>
    have tail:=ih (fun k hk=>inv k (List.mem_cons_of_mem _ hk)) (fun k hk=>edges k (List.mem_cons_of_mem _ hk))
    have carried:=GibbsBarrier.mass_average K w _ (inv K List.mem_cons_self) (outside_nonneg goal ks)
    calc
      _ ≤ mass w (fun x=>entry K goal x+average K (outside goal (scheduled goal ks)) x) :=
        Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (step K goal ks x) (hw x))
      _ = mass w (entry K goal)+mass w (average K (outside goal (scheduled goal ks))) := by
        simp [mass,mul_add,Finset.sum_add_distrib]
      _ ≤ _ := by
        rw [flow_eq K w goal B (edges K List.mem_cons_self)]
        exact add_le_add_left (carried.trans tail) _

/-- A bound by the actual incoming probability flows. The initial weight μ
can be normalized to a probability law; only domination and zero initial
target mass are needed for the stated inequality. -/
theorem schedule_flow (w μ : A→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀x,0≤w x)
    (dom : ∀x,μ x≤C*w x) (goal : A→Prop) [DecidablePred goal] (initial : ∀x,goal x→μ x=0)
    (B : Finset A) (ks : List (Kernel A)) (inv : ∀K∈ks,Subinvariant K w)
    (edges : ∀K∈ks,Boundary K goal B) :
    mass μ (scheduled goal ks)≤C*(ks.map (fun K=>cutFlow K w goal B)).sum := by
  calc
    _ = mass μ (outside goal (scheduled goal ks)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : goal x <;> simp [outside,h,initial]
    _ ≤ mass (fun x=>C*w x) (outside goal (scheduled goal ks)) :=
      Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (dom x) (outside_nonneg goal ks x))
    _ = C*mass w (outside goal (scheduled goal ks)) := by simp [mass,Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (accumulated w hw goal B ks inv edges) hC

theorem schedule_boundary (w μ : A→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀x,0≤w x)
    (dom : ∀x,μ x≤C*w x) (goal : A→Prop) [DecidablePred goal] (initial : ∀x,goal x→μ x=0)
    (B : Finset A) (ks : List (Kernel A)) (inv : ∀K∈ks,Subinvariant K w)
    (edges : ∀K∈ks,Boundary K goal B) :
    mass μ (scheduled goal ks)≤(ks.length:ℝ)*C*(∑x∈B,w x) := by
  have bound (ls : List (Kernel A)) : (ls.map (fun K=>cutFlow K w goal B)).sum≤(ls.length:ℝ)*(∑x∈B,w x) := by
    induction ls with
    | nil=>simp
    | cons K ls ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [flow_le K w hw goal B,ih]
  have base:=schedule_flow w μ C hC hw dom goal initial B ks inv edges
  exact (base.trans (mul_le_mul_of_nonneg_left (bound ks) hC)).trans_eq (by ring)

theorem flow_hit (K : Kernel A) (w μ : A→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀x,0≤w x)
    (dom : ∀x,μ x≤C*w x) (inv : Subinvariant K w) (goal : A→Prop) [DecidablePred goal]
    (initial : ∀x,goal x→μ x=0) (B : Finset A) (edges : Boundary K goal B) (t : ℕ) :
    mass μ (GibbsBarrier.hit K goal t)≤(t:ℝ)*C*cutFlow K w goal B := by
  have same (J : Kernel A) (m : J∈List.replicate t K) : J=K := (List.mem_replicate.mp m).2
  have h:=schedule_flow w μ C hC hw dom goal initial B (List.replicate t K)
    (fun J m=>same J m ▸ inv) (fun J m=>same J m ▸ edges)
  simpa only [fixed,List.map_replicate,List.sum_replicate,nsmul_eq_mul,mul_left_comm,mul_assoc] using h

/-- A fixed-chain bound against the standard finite-time first-hit law. -/
theorem boundary_hit (K : Kernel A) (w μ : A→ℝ) (C : ℝ) (hC : 0≤C) (hw : ∀x,0≤w x)
    (dom : ∀x,μ x≤C*w x) (inv : Subinvariant K w) (goal : A→Prop) [DecidablePred goal]
    (initial : ∀x,goal x→μ x=0) (B : Finset A) (edges : Boundary K goal B) (t : ℕ) :
    mass μ (GibbsBarrier.hit K goal t)≤(t:ℝ)*C*(∑x∈B,w x) :=
  (flow_hit K w μ C hC hw dom inv goal initial B edges t).trans
    (mul_le_mul_of_nonneg_left (flow_le K w hw goal B) (mul_nonneg (Nat.cast_nonneg t) hC))

end
end PhysicalPnp.DetectorPlacementGateway
