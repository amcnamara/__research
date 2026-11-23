import PhysicalPnp.RandomScanLaws

/-! What an observer can decide from every yes/no threshold bit on a single
Markov trajectory when the alternative process always reports false. The
test may use the complete trace and independent private randomization. -/

namespace PhysicalPnp.ImprovementTrace

open GibbsBarrier (Kernel average hit)
noncomputable section

variable {α : Type*} [Fintype α]

/-- The reader returns its probability of declaring yes from a completed bit trace. -/
def observe (K : Kernel α) (goal : α → Prop) [DecidablePred goal] :
    ℕ → (List Bool → ℝ) → α → ℝ
  | 0,read,x => read [decide (goal x)]
  | t+1,read,x => average K (observe K goal t (fun rest => read (decide (goal x)::rest))) x

private theorem average_const (K : Kernel α) (a : ℝ) (x : α) : average K (fun _ => a) x = a := by
  simp only [average,← Finset.sum_mul,K.total,one_mul]

private theorem affine (K : Kernel α) (a b : ℝ) (f : α→ℝ) (x : α) :
    average K (fun y => a+b*f y) x = a+b*average K f x := by
  rw [RandomScanLaws.average_add,average_const]
  simp only [average,Finset.mul_sum,mul_left_comm b]

theorem observe_const (K : Kernel α) (goal : α → Prop) [DecidablePred goal]
    (t : ℕ) (a : ℝ) (x : α) : observe K goal t (fun _ => a) x = a := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [observe,funext ih,average_const]

theorem false_trace (K : Kernel α) (goal : α → Prop) [DecidablePred goal]
    (impossible : ∀ y, ¬goal y) (t : ℕ) (read : List Bool → ℝ) (x : α) :
    observe K goal t read x = read (List.replicate (t+1) false) := by
  induction t generalizing read x with
  | zero => simp [observe,impossible]
  | succ t ih => simp only [observe,decide_eq_false (impossible x),funext (ih _),average_const,List.replicate_succ]

private theorem mono (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ)
    (f g : List Bool → ℝ) (bound : ∀ l, l.length=t+1 → f l≤g l) (x : α) :
    observe K goal t f x ≤ observe K goal t g x := by
  induction t generalizing f g x with
  | zero => exact bound _ rfl
  | succ t ih =>
    apply RandomScanLaws.average_mono
    exact fun y => ih _ _ (fun l hl => bound _ (by simp [hl])) y

def report (fallback : ℝ) (trace : List Bool) : ℝ := if true∈trace then 1 else fallback

private theorem report_empty (a : ℝ) (t : ℕ) : report a (List.replicate t false)=a := by
  simp [report]

private theorem false_list {l : List Bool} (none : true∉l) : l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have tail : true∉bs := fun h => none (List.mem_cons_of_mem _ h)
    have bit : b=false := by
      cases b with
      | false => rfl
      | true => exact (none List.mem_cons_self).elim
    rw [List.length_cons,List.replicate_succ,bit,← ih tail]

/-- Reporting yes after a single observed hit attains the largest acceptance
probability of any reader with the same response to an all-false trace. -/
theorem report_exact (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ) (a : ℝ) (x : α) :
    observe K goal t (report a) x = a+(1-a)*hit K goal t x := by
  induction t generalizing x with
  | zero =>
    by_cases h : goal x <;> simp [observe,report,hit,GibbsBarrier.mark,h]
  | succ t ih =>
    by_cases h : goal x
    · have always : (fun l => report a (decide (goal x)::l)) = fun _ => 1 := by funext l; simp [report,h]
      have allOne : observe K goal t (fun _ => 1) = fun _ => 1 := funext (observe_const K goal t 1)
      simp only [observe,always,hit,if_pos h,allOne,average_const,mul_one]
      ring
    · have pass : (fun l => report a (decide (goal x)::l)) = report a := by funext l; simp [report,h]
      simp only [observe,pass,funext ih,affine,hit,if_neg h]

theorem acceptance_le (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ)
    (read : List Bool → ℝ) (valid : ∀ l, read l≤1) (x : α) :
    let a := read (List.replicate (t+1) false)
    observe K goal t read x ≤ a+(1-a)*hit K goal t x := by
  dsimp only
  rw [← report_exact]
  apply mono
  intro l length
  by_cases seen : true∈l
  · simpa [report,seen] using valid l
  · simp only [report,if_neg seen]
    exact (congrArg read ((false_list seen).trans (congrArg (fun k => List.replicate k false) length))).le

/-- The no process emits t+1 false bits. The yes process is the given
correlated trajectory. A single randomized reader is shared by the two. -/
def Feasible (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ) (x : α) (err : ℝ) :=
  ∃ read : List Bool → ℝ, (∀ l, 0≤read l ∧ read l≤1) ∧
    read (List.replicate (t+1) false) ≤ err ∧ 1-err ≤ observe K goal t read x

theorem minimax (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ) (x : α)
    {err : ℝ} (lo : 0≤err) (hi : err≤1) :
    Feasible K goal t x err ↔ (1-hit K goal t x)/(2-hit K goal t x) ≤ err := by
  obtain ⟨_,one⟩ := GibbsBarrier.hit_mem K goal t x
  have den : 0<2-hit K goal t x := by linarith
  rw [div_le_iff₀ den]
  constructor
  · rintro ⟨read,valid,absent,power⟩
    have best := power.trans (acceptance_le K goal t read (fun l => (valid l).2) x)
    nlinarith only [best,mul_nonneg (sub_nonneg.mpr absent) (sub_nonneg.mpr one)]
  · intro rate
    refine ⟨report err,fun l => ?_,(report_empty _ _).le,?_⟩
    · unfold report
      split <;> first | exact ⟨zero_le_one,le_rfl⟩ | exact ⟨lo,hi⟩
    · rw [report_exact]
      linarith only [rate]

theorem one_third (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (t : ℕ) (x : α) :
    Feasible K goal t x (1/3) ↔ 1/2 ≤ hit K goal t x := by
  rw [minimax K goal t x (by norm_num) (by norm_num)]
  have h := (GibbsBarrier.hit_mem K goal t x).2
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro a <;> linarith

end
end PhysicalPnp.ImprovementTrace
