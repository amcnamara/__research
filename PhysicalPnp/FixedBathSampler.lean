import PhysicalPnp.ReferenceChain

/-! An exact sampler for one decorating path. At the fixed defect weight 1/2 a free
step stays on two of three tickets. Conditioning the final spin costs at most three
path proposals on average, independently of the length or the chosen endpoints. -/

namespace PhysicalPnp.FixedBathSampler

open HotChain

def move (b : Bool) (t : Fin 3) : Bool := if t=2 then !b else b

private theorem step_sum (b : Bool) (f : Bool → ℚ) :
    (∑ t : Fin 3, f (move b t)) = 2*∑ a : Bool, (1/2:ℚ)^mismatch b a * f a := by
  have h0 : (0:Fin 3) ≠ 2 := by decide
  have h1 : (1:Fin 3) ≠ 2 := by decide
  cases b <;> rw [Fin.sum_univ_three,Fintype.sum_bool] <;>
    norm_num [move,mismatch,h0,h1] <;> ring

def draw : (n : ℕ) → Bool → Bool → (Fin (n+1) → Fin 3) → Option (Spins n)
  | 0, left, right, u => if move left (u 0)=right then some Fin.elim0 else none
  | n+1, left, right, u =>
    let b := move left (u 0)
    (draw n b right (Fin.tail u)).map (Fin.cons b)

def score (g : α → ℚ) (x : Option α) : ℚ := x.elim 0 g

private theorem score_map (g : β → ℚ) (f : α → β) (x : Option α) :
    score g (x.map f) = score (fun a => g (f a)) x := by cases x <;> rfl

private theorem head_sum (f : (Fin (n+1) → α) → ℚ) [Fintype α] :
    (∑ u, f u) = ∑ a : α, ∑ u : Fin n → α, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f,Fintype.sum_prod_type]
  rfl

/-- Unnormalized law of one proposal. Each prescribed path has two tickets
for each agreeing bond and one for each disagreeing bond. -/
theorem draw_sum (n : ℕ) (left right : Bool) (g : Spins n → ℚ) :
    (∑ u, score g (draw n left right u)) =
      2^(n+1) * ∑ x, (1/2:ℚ)^energy n left right x * g x := by
  induction n generalizing left with
  | zero =>
    let v := g Fin.elim0
    have const : g = fun _ => v := funext fun x => congrArg g (Subsingleton.elim x Fin.elim0)
    rw [const]
    rw [head_sum]
    simp only [draw,Fin.cons_zero,Finset.univ_unique,Finset.sum_singleton]
    have h0 : (0:Fin 3) ≠ 2 := by decide
    have h1 : (1:Fin 3) ≠ 2 := by decide
    cases left <;> cases right <;> rw [Fin.sum_univ_three] <;>
      norm_num [move,score,energy,mismatch,h0,h1] <;> ring
  | succ n ih =>
    rw [head_sum, head_sum (fun x : Spins (n+1) => (1/2:ℚ)^energy (n+1) left right x * g x)]
    simp only [draw,Fin.cons_zero,Fin.tail_cons,score_map,ih,energy,pow_add,mul_assoc,← Finset.mul_sum]
    rw [step_sum left (fun b => ∑ x, (1/2:ℚ)^energy n b right x * g (Fin.cons b x))]
    simp only [pow_one]

def accept (n : ℕ) (left right : Bool) : ℚ :=
  HotSampling.uniform (fun u => score (fun _ => 1) (draw n left right u))

theorem acceptance (n : ℕ) (left right : Bool) :
    accept n left right = (2/3:ℚ)^(n+1) * Gibbs.partition (energy n left right) (1/2) := by
  rw [accept,HotSampling.uniform,draw_sum]
  simp only [mul_one,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    Gibbs.partition,div_pow]
  ring

/-- A successful walk is exactly the Gibbs distribution at the chosen endpoints. -/
theorem accepted_law (n : ℕ) (left right : Bool) (g : Spins n → ℚ) :
    HotSampling.uniform (fun u => score g (draw n left right u)) / accept n left right =
      (∑ x, (1/2:ℚ)^energy n left right x * g x) / Gibbs.partition (energy n left right) (1/2) := by
  rw [HotSampling.uniform,draw_sum,acceptance]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  have p := Gibbs.partition_pos (energy n left right) (by norm_num : 0 < (1/2:ℚ))
  field_simp
  ring

private theorem last_step_band (left right : Bool) :
    1/3 ≤ accept 0 left right ∧ accept 0 left right ≤ 2/3 := by
  cases left <;> cases right <;> norm_num [acceptance,Gibbs.partition,energy,mismatch]

theorem acceptance_band (n : ℕ) (left right : Bool) :
    1/3 ≤ accept n left right ∧ accept n left right ≤ 2/3 := by
  induction n generalizing left with
  | zero => exact last_step_band left right
  | succ n ih =>
    have f := ih false
    have t := ih true
    have eq : accept (n+1) left right =
        (2/3:ℚ)*((1/2:ℚ)^mismatch left false * accept n false right +
          (1/2:ℚ)^mismatch left true * accept n true right) := by
      simp only [acceptance]
      change _ * HotChain.partition (n+1) left right _ = _
      rw [HotChain.step,pow_succ]
      change _ = _ * (_ * (_ * HotChain.partition n false right _) + _ * (_ * HotChain.partition n true right _))
      ring
    rw [eq]
    cases left <;> norm_num [mismatch] <;> constructor <;> linarith only [f.1,f.2,t.1,t.2]

theorem attempts_le_three (n r : ℕ) (left right : Bool) :
    HotSampling.attempts (accept n left right) r ≤ 3 := by
  have band := acceptance_band n left right
  have pos : 0 ≤ 1-accept n left right := by linarith only [band.2]
  induction r with
  | zero => norm_num [HotSampling.attempts]
  | succ r ih =>
    have lim := mul_le_mul_of_nonneg_left ih pos
    rw [HotSampling.attempts]
    linarith only [lim,band.1]

end PhysicalPnp.FixedBathSampler
