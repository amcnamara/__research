import PhysicalPnp.DetectorPlacementGateway

/-! First entry with changing reference weights. Only trajectories still
outside the target are sent to the next step. A change of reference is
charged by the positive part of the surviving mass it fails to cover. -/
namespace PhysicalPnp.DetectorPlacementDriven

open GibbsBarrier (Kernel mass average mark Subinvariant)
open DetectorPlacementGateway (Boundary scheduled cutFlow)
open scoped BigOperators
noncomputable section
variable {A : Type*} [Fintype A]

def remove (goal : A→Prop) [DecidablePred goal] (u : A→ℝ) (x : A) :=
  if goal x then 0 else u x

/-- A transition on survivors only. No trajectory which had already arrived
at its initial or final endpoint is propagated by this kernel. -/
def killed (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (u : A→ℝ) (y : A) :=
  if goal y then 0 else ∑x,remove goal u x*K.prob x y

/-- Positive discrepancy on surviving states, summed without cancellation. -/
def excess (goal : A→Prop) [DecidablePred goal] (u v : A→ℝ) :=
  ∑x,if goal x then 0 else max (u x-v x) 0

private theorem mass_remove (goal : A→Prop) [DecidablePred goal] (u f : A→ℝ) :
    mass (remove goal u) f=mass u (remove goal f) := by
  apply Finset.sum_congr rfl; intro x _
  by_cases h : goal x <;> simp [remove,h]

omit [Fintype A] in
private theorem away_equal (goal : A→Prop) [DecidablePred goal] (u : A→ℝ) (h : ∀x,goal x→u x=0) :
    remove goal u=u := by funext x; by_cases hx : goal x <;> simp [remove,h,hx]

private theorem push_mass (K : Kernel A) (u f : A→ℝ) :
    mass u (average K f)=mass (fun y=>∑x,u x*K.prob x y) f := by
  simp only [mass,average,Finset.mul_sum,Finset.sum_mul,mul_assoc]; exact Finset.sum_comm

private theorem split_target (goal : A→Prop) [DecidablePred goal] (ks : List (Kernel A)) :
    scheduled goal ks=fun x=>mark goal x+remove goal (scheduled goal ks) x := by
  funext x
  by_cases h : goal x
  · cases ks <;> simp [scheduled,mark,remove,h]
  · simp [mark,remove,h]

/-- The first step either enters now or leaves exactly the indicated killed
law for later steps. This is an equality at every horizon. -/
theorem first_step (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (B : Finset A)
    (edges : Boundary K goal B) (u : A→ℝ) (ks : List (Kernel A)) :
    mass (remove goal u) (scheduled goal (K::ks)) =
      cutFlow K u goal B+mass (killed K goal u) (scheduled goal ks) := by
  let f:=scheduled goal ks
  have propagate : mass (remove goal u) (scheduled goal (K::ks))=mass (remove goal u) (average K f) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h : goal x <;> simp [remove,scheduled,f,h]
  rw [propagate]
  conv_lhs => simp only [f]; rw [split_target goal ks]
  simp only [RandomScanLaws.average_add,mass,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [←DetectorPlacementGateway.flow_eq K u goal B edges]
    exact mass_remove goal u (average K (mark goal))
  · change mass (remove goal u) (average K (remove goal f))=mass (killed K goal u) f
    rw [push_mass,←mass_remove]
    rfl

theorem killed_le (K : Kernel A) (goal : A→Prop) [DecidablePred goal] (w : A→ℝ)
    (hw : ∀x,0≤w x) (inv : Subinvariant K w) (y : A) : killed K goal w y≤w y := by
  by_cases found : goal y
  · simp [killed,found,hw]
  · simp only [killed,if_neg found]
    apply le_trans _ (inv y)
    apply Finset.sum_le_sum; intro x _
    apply mul_le_mul_of_nonneg_right _ (K.nonneg x y)
    by_cases hx : goal x <;> simp [remove,hx,hw]

theorem comparison (goal : A→Prop) [DecidablePred goal] (u w f : A→ℝ)
    (box : ∀x,0≤f x ∧ f x≤1) :
    mass (remove goal u) f ≤ excess goal u w+mass (remove goal w) f := by
  simp only [excess,mass,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  by_cases hx : goal x
  · simp [remove,hx]
  · simp only [remove,if_neg hx]
    have h := mul_le_mul_of_nonneg_right (le_max_left (u x-w x) 0) (box x).1
    have cap := mul_le_of_le_one_right (le_max_right (u x-w x) 0) (box x).2
    linarith only [h,cap]

theorem excess_zero (goal : A→Prop) [DecidablePred goal] (u w : A→ℝ)
    (dom : ∀x,¬goal x→u x≤w x) : excess goal u w=0 := by
  apply Finset.sum_eq_zero; intro x _
  by_cases h : goal x
  · simp [h]
  · simp [h,max_eq_right (sub_nonpos.mpr (dom x h))]

/-- A stage supplies its own reference weight. It need not be normalized or
strictly positive. The generic discrepancy bound below does not require
different stages to share a stationary distribution. -/
structure Stage (A : Type*) [Fintype A] where
  kernel : Kernel A
  reference : A→ℝ

def price (goal : A→Prop) [DecidablePred goal] (B : Finset A) :
    (A→ℝ) → List (Stage A) → ℝ
  | _,[] => 0
  | u,s::ss => excess goal u s.reference+cutFlow s.kernel s.reference goal B+
      price goal B (killed s.kernel goal s.reference) ss

/-- Each change is paid at most once. There is no discrepancy charge after
the final update, and no charge at any state already in the target. -/
theorem change_of_measure (goal : A→Prop) [DecidablePred goal] (B : Finset A) (u : A→ℝ)
    (initial : ∀x,goal x→u x=0) (ss : List (Stage A)) (edges : ∀s∈ss,Boundary s.kernel goal B) :
    mass u (scheduled goal (ss.map Stage.kernel))≤price goal B u ss := by
  induction ss generalizing u with
  | nil=>
    have zero (x : A) : u x*mark goal x=0 := by by_cases h : goal x <;> simp [mark,h,initial]
    simp [scheduled,mass,price,zero]
  | cons s ss ih=>
    have h := comparison goal u s.reference (scheduled goal (s.kernel::ss.map Stage.kernel))
      (DetectorPlacementGateway.scheduled_mem _ _)
    rw [away_equal goal u initial,first_step s.kernel goal B (edges s List.mem_cons_self)] at h
    have tail := ih (killed s.kernel goal s.reference) (fun x hx=>by simp [killed,hx])
      (fun t ht=>edges t (List.mem_cons_of_mem _ ht))
    simp only [price,List.map_cons]
    linarith only [h,tail]

/-- If the supplied next reference dominates the killed previous one, the
error term vanishes, even if the unconditioned weights differ on targets. -/
def Compatible (goal : A→Prop) [DecidablePred goal] : (A→ℝ) → List (Stage A) → Prop
  | _,[] => True
  | u,s::ss => (∀x,¬goal x → u x≤s.reference x) ∧ Compatible goal (killed s.kernel goal s.reference) ss

theorem compatible_price (goal : A→Prop) [DecidablePred goal] (B : Finset A) (u : A→ℝ)
    (ss : List (Stage A)) (ok : Compatible goal u ss) :
    price goal B u ss=(ss.map (fun s=>cutFlow s.kernel s.reference goal B)).sum := by
  induction ss generalizing u with
  | nil=>rfl
  | cons s ss ih=>simp only [price,List.map_cons,List.sum_cons,excess_zero goal u s.reference ok.1,zero_add,
      ih _ ok.2]

/-- A window of `t` updates starting at public time `i`, in chronological
order. Both kernels and reference weights can be selected separately at
every tick. -/
def window (f : ℕ→X) (i : ℕ) : ℕ → List X
  | 0 => []
  | t+1 => f i :: window f (i+1) t

theorem window_map (f : ℕ→X) (g : X→Y) (i t : ℕ) :
    (window f i t).map g=window (fun j=>g (f j)) i t := by
  induction t generalizing i with | zero=>rfl | succ t ih=>simp [window,ih]

theorem window_mem (f : ℕ→X) (i t : ℕ) (x : X) :
    x∈window f i t ↔ ∃j,i≤j ∧ j < i + t ∧ f j=x := by
  induction t generalizing i with
  | zero=>simp [window]; omega
  | succ t ih=>
    rw [window,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,lo,hi,eq⟩)
      · exact ⟨i,le_rfl,by omega,rfl⟩
      · exact ⟨j,by omega,by omega,eq⟩
    · rintro ⟨j,lo,hi,rfl⟩
      by_cases eq : i=j
      · exact Or.inl (eq ▸ rfl)
      · exact Or.inr ⟨j,by omega,by omega,rfl⟩

theorem window_sum (f : ℕ→ℝ) (i t : ℕ) :
    (window f i t).sum=∑j∈Finset.range t,f (i+j) := by
  induction t generalizing i with
  | zero=>simp [window]
  | succ t ih=>
    rw [window,List.sum_cons,ih,Finset.sum_range_succ']
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,add_comm]

private theorem compatible_window (goal : A→Prop) [DecidablePred goal] (K : ℕ→Kernel A) (w : ℕ→A→ℝ)
    (i t : ℕ) (u : A→ℝ) (start : 0<t→∀x,¬goal x→u x≤w i x)
    (next : ∀j,i≤j→j+1 < i + t→∀x,¬goal x→killed (K j) goal (w j) x≤w (j+1) x) :
    Compatible goal u (window (fun j=>⟨K j,w j⟩) i t) := by
  induction t generalizing i u with
  | zero=>trivial
  | succ t ih=>
    refine ⟨start (by omega),ih (i+1) _ (fun h=>next i le_rfl (by omega)) ?_⟩
    intro j lo hi; exact next j (by omega) (by omega)

/-- Only actual origins of updates, and changes between such origins, are
needed. A proposed weight at the time after the final update is immaterial. -/
theorem prefix_flow (goal : A→Prop) [DecidablePred goal] (B : Finset A) (μ : A→ℝ)
    (initial : ∀x,goal x→μ x=0) (K : ℕ→Kernel A) (w : ℕ→A→ℝ) (t : ℕ)
    (start : 0<t→∀x,¬goal x→μ x≤w 0 x)
    (next : ∀j,j+1<t→∀x,¬goal x→killed (K j) goal (w j) x≤w (j+1) x)
    (edges : ∀j,j<t→Boundary (K j) goal B) :
    mass μ (scheduled goal (window K 0 t))≤∑j∈Finset.range t,cutFlow (K j) (w j) goal B := by
  let f (j : ℕ) : Stage A:=⟨K j,w j⟩
  have ok := compatible_window goal K w 0 t μ start (fun j _ hj=>next j (by omega))
  have b := change_of_measure goal B μ initial (window f 0 t) (by
    intro s mem; obtain ⟨j,_,hi,rfl⟩:=(window_mem ..).mp mem; exact edges j (by omega))
  rw [compatible_price goal B μ _ ok,window_map,window_map,window_sum] at b
  simpa only [f,Nat.zero_add] using b

end
end PhysicalPnp.DetectorPlacementDriven
