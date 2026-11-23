import PhysicalPnp.WarmCavityMessages

/-! Integer evaluation and truncation of a signed, bounded-branching tree
of binary messages. The public child lists can reuse a subproblem label.
Each integer pair stores unnormalized false/true weights. -/

namespace PhysicalPnp.WarmCavityMessages

abbrev Weights := ℕ × ℕ
def Positive (w : Weights) : Prop := 0 < w.1 ∧ 0 < w.2

def odds {K : Type*} [DivisionSemiring K] (w : Weights) : K := (w.2 : K)/w.1

structure Tree (A : Type*) where
  children : A → List (Bool × A)
  unary : A → Weights

/-- Both possible parent weights, with an immaterial factor of four per edge. -/
def send (negative : Bool) (w : Weights) : Weights :=
  let same := 4*w.1+3*w.2
  let diff := 3*w.1+4*w.2
  if negative then (diff,same) else (same,diff)

/-- Use neutral boundary odds at the depth cut. Each child pair is computed once. -/
def eval (T : Tree A) : ℕ → A → Weights
  | 0, _ => (1,1)
  | d+1,u => T.unary u * ((T.children u).map (fun e => send e.1 (eval T d e.2))).prod

/-- One exact recursive step, also usable directly for rational graph odds. -/
def aggregate {K : Type*} [Field K] (root : K) (children : List (Bool × A)) (f : A → K) : K :=
  root * (children.map (fun e => factor e.1 (f e.2))).prod

theorem send_pos (s : Bool) {w : Weights} (hw : Positive w) : Positive (send s w) := by
  obtain ⟨a,b⟩ := hw
  cases s <;> constructor <;> dsimp [send] <;> positivity

private theorem product_pos (L : List Weights) (h : ∀ w ∈ L, Positive w) : Positive L.prod := by
  induction L with
  | nil => exact ⟨by decide,by decide⟩
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun w hw => h w (by simp [hw]))
    exact ⟨Nat.mul_pos ha.1 hl.1,Nat.mul_pos ha.2 hl.2⟩

theorem eval_pos (T : Tree A) (hu : ∀ u, Positive (T.unary u)) (d : ℕ) (u : A) : Positive (eval T d u) := by
  induction d generalizing u with
  | zero => simp [eval,Positive]
  | succ d ih =>
    have hp := product_pos ((T.children u).map (fun e => send e.1 (eval T d e.2))) (by
      intro w hw
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      exact send_pos _ (ih _))
    exact ⟨Nat.mul_pos (hu u).1 hp.1,Nat.mul_pos (hu u).2 hp.2⟩

theorem odds_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {w : Weights}
    (hw : Positive w) : 0 < (odds w : K) := by
  exact div_pos (by exact_mod_cast hw.2) (by exact_mod_cast hw.1)

theorem odds_send {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Bool) {w : Weights}
    (hw : Positive w) : (odds (send s w) : K) = factor s (odds w) := by
  have ha : 0 < (w.1:K) := by exact_mod_cast hw.1
  have hb : 0 < (w.2:K) := by exact_mod_cast hw.2
  cases s <;> dsimp [odds,send,factor] <;> push_cast <;> field_simp

theorem odds_mul {K : Type*} [Field K] (a b : Weights) : (odds (a*b) : K) = odds a * odds b := by
  simp only [odds,Prod.fst_mul,Prod.snd_mul,Nat.cast_mul]
  ring

theorem odds_product {K : Type*} [Field K] (L : List Weights) : (odds L.prod : K) = (L.map odds).prod := by
  induction L with
  | nil => simp [odds]
  | cons a l ih => simp [odds_mul,ih]

theorem eval_step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : Tree A) (hu : ∀ u, Positive (T.unary u)) (d : ℕ) (u : A) :
    (odds (eval T (d+1) u) : K) = aggregate (odds (T.unary u)) (T.children u) (fun v => odds (eval T d v)) := by
  simp only [eval,aggregate,odds_mul,odds_product,List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  exact odds_send _ (eval_pos T hu d _)

private theorem log_product (L : List ℝ) (hp : ∀ t ∈ L, 0 < t) :
    Real.log L.prod = (L.map Real.log).sum ∧ 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := hp a (by simp)
    obtain ⟨eq,pos⟩ := ih (fun t ht => hp t (by simp [ht]))
    simp only [List.prod_cons,List.map_cons,List.sum_cons,Real.log_mul ha.ne' pos.ne',eq]
    exact ⟨trivial,mul_pos ha pos⟩

theorem log_aggregate {a : ℝ} (ha : 0 < a) (C : List (Bool × A)) {f : A → ℝ}
    (hf : ∀ v, 0 < f v) :
    Real.log (aggregate a C f) = Real.log a + (C.map (fun e => Real.log (factor e.1 (f e.2)))).sum := by
  obtain ⟨eq,pos⟩ := log_product (C.map (fun e => factor e.1 (f e.2))) (by
    intro t ht
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact factor_pos _ (hf _).le)
  simp [aggregate,Real.log_mul ha.ne' pos.ne',eq,List.map_map,Function.comp_def]

private theorem sum_error (L : List A) (f g : A → ℝ) (B : ℝ) (h : ∀ e ∈ L, |f e-g e| ≤ B) :
    |(L.map f).sum - (L.map g).sum| ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show f a+(l.map f).sum-(g a+(l.map g).sum) = (f a-g a)+((l.map f).sum-(l.map g).sum) by ring]
    exact (abs_add_le ..).trans (by linarith only [ha,hl])

private theorem step_error {a : ℝ} (ha : 0 < a) (C : List (Bool × A)) {f g : A → ℝ}
    (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v) (B : ℝ)
    (h : ∀ e ∈ C, |Real.log (factor e.1 (f e.2)) - Real.log (factor e.1 (g e.2))| ≤ B) :
    |Real.log (aggregate a C f)-Real.log (aggregate a C g)| ≤ C.length*B := by
  rw [log_aggregate ha C hf,log_aggregate ha C hg,add_sub_add_left_eq_sub]
  exact sum_error _ _ _ _ h

/-- The target may be any family of exact positive odds satisfying the
displayed recursion. No upper or lower bound on its boundary odds is needed. -/
theorem log_error (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (hu : ∀ u, Positive (T.unary u)) (target : A → ℝ) (ht : ∀ u, 0 < target u)
    (recursion : ∀ u, target u = aggregate (odds (T.unary u)) (T.children u) target) (d : ℕ) (u : A) :
    |Real.log (odds (eval T (d+1) u)) - Real.log (target u)| ≤ 4*(4/7)^d := by
  induction d generalizing u with
  | zero =>
    rw [eval_step T hu,recursion u]
    have h := step_error (odds_pos (hu u)) (T.children u) (fun v => odds_pos (eval_pos T hu 0 v)) ht 1
      (fun e _ => log_factor_diameter _ (odds_pos (eval_pos T hu 0 e.2)).le (ht e.2).le)
    have size : ((T.children u).length:ℝ) ≤ 4 := by exact_mod_cast branch u
    simpa using h.trans (by simpa using size : ((T.children u).length:ℝ)*1 ≤ 4)
  | succ d ih =>
    rw [eval_step T hu,recursion u]
    have h := step_error (odds_pos (hu u)) (T.children u) (fun v => odds_pos (eval_pos T hu (d+1) v)) ht
      ((1/7)*(4*(4/7)^d)) (fun e _ => (log_contraction e.1 (odds_pos (eval_pos T hu (d+1) e.2)) (ht e.2)).trans
        (mul_le_mul_of_nonneg_left (ih _) (by norm_num)))
    have size : ((T.children u).length:ℝ) ≤ 4 := by exact_mod_cast branch u
    calc
      _ ≤ _ := h
      _ ≤ 4*((1/7)*(4*(4/7)^d)) := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by rw [pow_succ]; ring

end PhysicalPnp.WarmCavityMessages
