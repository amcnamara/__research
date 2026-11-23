import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Finite-time first-hit bounds for a Gibbs-subinvariant preparation kernel.
A positive-weight trajectory to the target must encounter the chosen high-energy set. -/

namespace PhysicalPnp.GibbsBarrier

open scoped BigOperators

noncomputable section

structure Kernel (α : Type*) [Fintype α] where
  prob : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ prob x y
  total : ∀ x, ∑ y, prob x y = 1

variable {α : Type*} [Fintype α]

def average (K : Kernel α) (f : α → ℝ) (x : α) := ∑ y, K.prob x y * f y
def mass (w f : α → ℝ) := ∑ x, w x * f x

def Subinvariant (K : Kernel α) (w : α → ℝ) := ∀ y, (∑ x, w x * K.prob x y) ≤ w y

def mark (event : α → Prop) [DecidablePred event] (x : α) : ℝ := if event x then 1 else 0

/-- Probability of hitting the target at least once, with the initial state at time zero. -/
def hit (K : Kernel α) (goal : α → Prop) [DecidablePred goal] : ℕ → α → ℝ
  | 0, x => mark goal x
  | t+1, x => if goal x then 1 else average K (hit K goal t) x

/-- Expected visit count, counting repeated returns separately. -/
def visits (K : Kernel α) (event : α → Prop) [DecidablePred event] : ℕ → α → ℝ
  | 0, x => mark event x
  | t+1, x => mark event x + average K (visits K event t) x

omit [Fintype α] in
private theorem mark_mem (event : α → Prop) [DecidablePred event] (x : α) :
    0 ≤ mark event x ∧ mark event x ≤ 1 := by
  by_cases h : event x <;> simp [mark,h]

private theorem average_nonneg (K : Kernel α) {f : α → ℝ} (nonneg : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ average K f x := Finset.sum_nonneg (fun y _ => mul_nonneg (K.nonneg x y) (nonneg _))

private theorem average_le_one (K : Kernel α) {f : α → ℝ} (bound : ∀ x, f x ≤ 1) (x : α) :
    average K f x ≤ 1 := by
  simpa only [average,mul_one,K.total] using
    Finset.sum_le_sum (s := Finset.univ) (fun (y : α) _ => mul_le_mul_of_nonneg_left (bound y) (K.nonneg x y))

theorem hit_mem (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ) (x : α) :
    0 ≤ hit K goal t x ∧ hit K goal t x ≤ 1 := by
  induction t generalizing x with
  | zero => exact mark_mem goal x
  | succ t ih =>
    by_cases h : goal x
    · simp [hit,h]
    · simpa only [hit,if_neg h] using
        And.intro (average_nonneg K (fun y => (ih y).1) x) (average_le_one K (fun y => (ih y).2) x)

theorem visits_nonneg (K : Kernel α) (event : α → Prop) [DecidablePred event] (t : ℕ) (x : α) :
    0 ≤ visits K event t x := by
  induction t generalizing x with
  | zero => exact (mark_mem event x).1
  | succ t ih => exact add_nonneg (mark_mem event x).1 (average_nonneg K ih x)

private theorem visited_here (K : Kernel α) (event : α → Prop) [DecidablePred event]
    {x : α} (here : event x) (t : ℕ) : 1 ≤ visits K event t x := by
  cases t with
  | zero => simp [visits,mark,here]
  | succ t =>
    simpa only [visits,mark,if_pos here,le_add_iff_nonneg_right] using average_nonneg K (visits_nonneg K event t) x

theorem mass_average (K : Kernel α) (w f : α → ℝ) (inv : Subinvariant K w) (pos : ∀ x, 0 ≤ f x) :
    mass w (average K f) ≤ mass w f := by
  calc
    _ = ∑ y, (∑ x, w x * K.prob x y) * f y := by
      simp only [mass,average,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ ≤ mass w f := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (inv y) (pos _))

theorem visit_mass (K : Kernel α) (w : α → ℝ) (inv : Subinvariant K w) (event : α → Prop)
    [DecidablePred event] (t : ℕ) : mass w (visits K event t) ≤ (t+1:ℝ) * mass w (mark event) := by
  induction t with
  | zero => simp [visits]
  | succ t ih =>
    have split : mass w (visits K event (t+1)) = mass w (mark event) + mass w (average K (visits K event t)) := by
      simp [mass,visits,mul_add,Finset.sum_add_distrib]
    rw [split]
    have h := (mass_average K w _ inv (visits_nonneg K event t)).trans ih
    push_cast
    linarith

def Local (adj : α → α → Prop) {t : ℕ} (path : Fin (t+1) → α) :=
  ∀ i : Fin t, adj (path i.castSucc) (path i.succ)

/-- Every local path from the specified preparation to a target ends beyond a mandatory visit. -/
def Barrier (adj : α → α → Prop) (start : α) (goal high : α → Prop) :=
  ∀ t (path : Fin (t+1) → α), path 0=start → Local adj path → goal (path (Fin.last t)) → ∃ i, high (path i)

private def Avoid (adj : α → α → Prop) (start : α) (high : α → Prop) (x : α) :=
  ∃ (t : ℕ) (q : Fin (t+1) → α), q 0=start ∧ q (Fin.last t)=x ∧ Local adj q ∧ ∀ i, ¬high (q i)

omit [Fintype α] in
private theorem avoid_start (adj : α → α → Prop) (start : α) (high : α → Prop) (low : ¬high start) :
    Avoid adj start high start := ⟨0,fun _ => start,rfl,rfl,fun i => i.elim0,fun _ => low⟩

omit [Fintype α] in
private theorem avoid_append {adj : α → α → Prop} {start x y : α} {high : α → Prop}
    (before : Avoid adj start high x) (edge : adj x y) (low : ¬high y) : Avoid adj start high y := by
  obtain ⟨t,q,first,last,localPath,below⟩ := before
  let next : Fin ((t+1)+1) → α := Fin.snoc q y
  have old (i : Fin (t+1)) : next i.castSucc = q i := Fin.snoc_castSucc _ _ _
  have added : next (Fin.last (t+1)) = y := Fin.snoc_last _ _
  refine ⟨t+1,next,(old 0).trans first,added,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [old,Fin.succ_last,added,last] using edge
    | cast i => simpa only [old,Fin.succ_castSucc] using localPath i
  · intro i
    induction i using Fin.lastCases with
    | last => rwa [added]
    | cast i => simpa only [old] using below i

omit [Fintype α] in
private theorem avoid_excludes {adj : α → α → Prop} {start x : α} {goal high : α → Prop}
    (wall : Barrier adj start goal high) (accessible : Avoid adj start high x) : ¬goal x := by
  obtain ⟨t,q,first,last,steps,below⟩ := accessible
  intro yes
  obtain ⟨i,hi⟩ := wall t q first steps (last.symm ▸ yes)
  exact below i hi

/-- A positive-probability step must respect the chosen local move relation.
An avoiding prefix extends through every such next state outside the barrier. -/
theorem hit_le_visits (K : Kernel α) (adj : α → α → Prop)
    (support : ∀ x y, 0<K.prob x y → adj x y) (start : α) (goal high : α → Prop)
    [DecidablePred goal] [DecidablePred high] (wall : Barrier adj start goal high) (t : ℕ) :
    hit K goal t start ≤ visits K high t start := by
  have go (n : ℕ) (x : α) (reachable : high x ∨ Avoid adj start high x) : hit K goal n x ≤ visits K high n x := by
    induction n generalizing x with
    | zero =>
      rcases reachable with here|accessible
      · exact (hit_mem K goal _ x).2.trans (visited_here K high here _)
      · simp only [hit,mark,if_neg (avoid_excludes wall accessible)]
        exact visits_nonneg K high 0 x
    | succ t ih =>
      rcases reachable with here|accessible
      · exact (hit_mem K goal _ x).2.trans (visited_here K high here _)
      · rw [hit,if_neg (avoid_excludes wall accessible),visits]
        apply le_add_of_nonneg_of_le (mark_mem high x).1
        apply Finset.sum_le_sum
        intro y _
        by_cases positive : 0<K.prob x y
        · apply mul_le_mul_of_nonneg_left _ positive.le
          by_cases highY : high y
          · exact ih y (.inl highY)
          · exact ih y (.inr (avoid_append accessible (support x y positive) highY))
        · rw [le_antisymm (le_of_not_gt positive) (K.nonneg x y)]
          simp
  by_cases here : high start
  · exact go t start (.inl here)
  · exact go t start (.inr (avoid_start adj start high here))

theorem barrier_mass (K : Kernel α) (w : α → ℝ) (nonneg : ∀ x, 0≤w x) (inv : Subinvariant K w)
    (adj : α → α → Prop) (support : ∀ x y, 0<K.prob x y → adj x y)
    (start : α) (goal high : α → Prop) [DecidablePred goal] [DecidablePred high]
    (wall : Barrier adj start goal high) (t : ℕ) :
    w start * hit K goal t start ≤ (t+1:ℝ) * mass w (mark high) := by
  calc
    _ ≤ w start * visits K high t start :=
      mul_le_mul_of_nonneg_left (hit_le_visits K adj support start goal high wall t) (nonneg _)
    _ ≤ mass w (visits K high t) := Finset.single_le_sum (fun x _ => mul_nonneg (nonneg x) (visits_nonneg K high t x)) (Finset.mem_univ start)
    _ ≤ _ := visit_mass K w inv high t

def highStates (E : α → ℕ) (a : ℕ) : Finset α := Finset.univ.filter (fun x => a ≤ E x)

theorem high_mass (E : α → ℕ) (a : ℕ) {z : ℝ} (hz : 0≤z) (cold : z≤1) :
    mass (fun x => z^(E x)) (mark (fun x => a ≤ E x)) ≤ ((highStates E a).card : ℝ)*z^a := by
  have term (x : α) : z^(E x)*mark (fun y => a ≤ E y) x ≤ if a≤E x then z^a else 0 := by
    by_cases h : a≤E x
    · simpa only [mark,if_pos h,mul_one] using pow_le_pow_of_le_one hz cold h
    · simp [mark,h]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => term x)).trans_eq
  rw [← Finset.sum_filter]
  simp [highStates]

/-- The entropic prefactor only counts states above the energy barrier. -/
theorem hit_high_card (K : Kernel α) (E : α → ℕ) (start : α) (goal : α → Prop) [DecidablePred goal]
    (adj : α → α → Prop) (support : ∀ x y, 0<K.prob x y → adj x y)
    {z : ℝ} (positive : 0<z) (cold : z≤1) (inv : Subinvariant K (fun x => z^(E x)))
    (H t : ℕ) (wall : Barrier adj start goal (fun x => E start+H≤E x)) :
    hit K goal t start ≤ (t+1:ℝ) * (highStates E (E start+H)).card * z^H := by
  have full := barrier_mass K (fun x => z^(E x)) (fun x => pow_nonneg positive.le _) inv adj support start goal _ wall t
  have cmp := full.trans (mul_le_mul_of_nonneg_left (high_mass E (E start+H) positive.le cold) (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos positive (E start))
  refine cmp.trans_eq ?_
  rw [pow_add]
  ring

theorem hit_bound (K : Kernel α) (E : α → ℕ) (start : α) (goal : α → Prop) [DecidablePred goal]
    (adj : α → α → Prop) (support : ∀ x y, 0<K.prob x y → adj x y)
    {z : ℝ} (positive : 0<z) (cold : z≤1) (inv : Subinvariant K (fun x => z^(E x)))
    (H t : ℕ) (wall : Barrier adj start goal (fun x => E start+H≤E x)) :
    hit K goal t start ≤ (t+1:ℝ) * Fintype.card α * z^H := by
  apply (hit_high_card K E start goal adj support positive cold inv H t wall).trans
  gcongr
  exact Finset.card_le_univ _

end

end PhysicalPnp.GibbsBarrier
