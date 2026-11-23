import PhysicalPnp.GibbsHeatCoins
import PhysicalPnp.ScanOccupancy

/-! Endpoint laws and first-arrival increments of a finite Markov chain.
Averaging prescribed heat-bath schedules over fresh, independent site draws
gives the repository's random-scan kernel. -/
namespace PhysicalPnp.RandomScanLaws

open GibbsBarrier (Kernel average hit mark)
open GibbsSingleSpin (Law)
open GibbsLastUpdate (Spins)
noncomputable section
variable {V α A : Type*} [Fintype V] [Fintype α]

def atTime (K : Kernel α) : ℕ → (α → ℝ) → α → ℝ
  | 0,f => f
  | t+1,f => average K (atTime K t f)

theorem average_mono (K : Kernel α) {f g : α→ℝ} (h : ∀ y,f y≤g y) (x : α) :
    average K f x≤average K g x := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h _) (K.nonneg x y))

theorem average_add (K : Kernel α) (f g : α→ℝ) (x : α) :
    average K (fun y => f y+g y) x=average K f x+average K g x := by simp [average,mul_add,Finset.sum_add_distrib]

@[simp] theorem atTime_const (K : Kernel α) (t : ℕ) (c : ℝ) (x : α) : atTime K t (fun _=>c) x=c := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [atTime,average,ih,← Finset.sum_mul,K.total,one_mul]

theorem atTime_mono (K : Kernel α) (t : ℕ) {f g : α→ℝ} (h : ∀ y,f y≤g y) (x : α) :
    atTime K t f x≤atTime K t g x := by
  induction t generalizing x with
  | zero => exact h x
  | succ t ih => exact average_mono K ih x

theorem atTime_add (K : Kernel α) (s t : ℕ) (f : α→ℝ) (x : α) :
    atTime K (s+t) f x=atTime K s (atTime K t f) x := by
  induction s generalizing x with
  | zero => simp [atTime]
  | succ s ih => simp only [Nat.succ_add,atTime,funext ih]

theorem hit_increment (K : Kernel α) (goal : α→Prop) [DecidablePred goal] (t : ℕ) (x : α) :
    hit K goal (t+1) x≤hit K goal t x+atTime K (t+1) (mark goal) x := by
  have pos (u : ℕ) (y : α) : 0≤atTime K u (mark goal) y := by
    simpa only [atTime_const] using atTime_mono K u (f:=fun _ => 0) (g:=mark goal)
      (fun k => by unfold mark; split <;> norm_num) y
  induction t generalizing x with
  | zero =>
    by_cases h : goal x
    · simpa only [hit,mark,if_pos h,le_add_iff_nonneg_right] using pos 1 x
    · simp only [hit,if_neg h,mark,zero_add,atTime]
      exact le_rfl
  | succ t ih =>
    by_cases h : goal x
    · simpa only [hit,if_pos h,le_add_iff_nonneg_right] using pos (t+2) x
    · simpa only [hit,if_neg h,average_add,atTime] using (average_mono K ih x)

/-- A uniform endpoint bound at one window length controls subsequent
first-arrival probability at every longer horizon by a union bound. -/
theorem late (K : Kernel α) (goal : α→Prop) [DecidablePred goal] (h t : ℕ) (d : ℝ)
    (window : ∀ x,atTime K h (mark goal) x≤d) (x : α) :
    hit K goal (h+t) x≤hit K goal h x+t*d := by
  have later (j : ℕ) : atTime K (h+j) (mark goal) x≤d := by
    rw [Nat.add_comm h j,atTime_add]
    simpa only [atTime_const] using atTime_mono K j window x
  induction t with
  | zero => simp
  | succ t ih =>
    have inc := hit_increment K goal (h+t) x
    have bound := later (t+1)
    simp only [Nat.add_assoc] at inc
    push_cast
    linarith

def lists (law : Law V) : ℕ → (List V → ℝ) → ℝ
  | 0,f => f []
  | t+1,f => ∑ i,law.p i*lists law t (fun L => f (i::L))

theorem lists_mono (law : Law V) (t : ℕ) {f g : List V→ℝ} (h : ∀ L,f L≤g L) :
    lists law t f≤lists law t g := by
  induction t generalizing f g with
  | zero => exact h []
  | succ t ih => exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (fun L => h (i::L))) (law.nonneg i))

theorem lists_linear [Fintype A] (law : Law V) (t : ℕ) (w : A→ℝ) (f : A→List V→ℝ) :
    lists law t (fun L => ∑a,w a*f a L)=∑a,w a*lists law t (f a) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [lists,ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem lists_seen [DecidableEq V] (law : Law V) (t : ℕ) (f : Finset V→ℝ) (U : Finset V) :
    lists law t (fun L => f (U∪L.toFinset))=ScanOccupancy.many law t f U := by
  induction t generalizing U with
  | zero => simp [lists,ScanOccupancy.many]
  | succ t ih =>
    simp only [lists,ScanOccupancy.many,ScanOccupancy.draw]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simpa only [List.toFinset_cons,Finset.union_insert,Finset.insert_union] using ih (insert i U)

theorem mixture_average (law : Law V) (family : V→Kernel α) (f : α→ℝ) (x : α) :
    (∑i,law.p i*average (family i) f x)=average (GibbsSingleSpin.mixture law family) f x := by
  simp only [average,GibbsSingleSpin.mixture,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- The outer average is over independent site choices. Conditional spin
draws inside the schedule retain their full dependence on the current state. -/
theorem schedule [DecidableEq V] (E : Spins V→ℕ) {z : ℝ} (hz : 0<z) (law : Law V)
    (t : ℕ) (f : Spins V→ℝ) (x : Spins V) :
    lists law t (fun L=>GibbsLastUpdate.run (GibbsHeatCoins.coins E hz) L f x)=
      atTime (GibbsSingleSpin.randomScan E hz law) t f x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [lists,GibbsLastUpdate.run,GibbsLastUpdate.one,lists_linear,ih,atTime]
    apply Eq.trans _ (mixture_average law (GibbsSingleSpin.site E hz) _ x)
    exact Finset.sum_congr rfl (fun i _ => congrArg (law.p i * ·) (GibbsHeatCoins.one_eq E hz i _ x))

end
end PhysicalPnp.RandomScanLaws
