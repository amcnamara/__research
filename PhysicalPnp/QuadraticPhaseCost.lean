import PhysicalPnp.QuadraticPhase

/-! Logical work, coefficient storage and exact output size for elimination. -/

namespace PhysicalPnp.QuadraticPhase

theorem mix_work {n} (c s t : Bool) (a b : Aff n) : (mix c s t a b).work = n + 1 := by
  induction a with
  | base => cases b; rfl
  | cons u a ih => cases b; simp [mix, ih]

theorem add_work {n} (q r : Quad n) : (add q r).work ≤ (n + 1) ^ 2 := by
  induction q with
  | base => cases r; rfl
  | @row n a q ih =>
    cases r with
    | row b r =>
      simp only [add, mix_work]
      nlinarith only [ih r]

theorem product_work {n} (a b : Aff n) : (product a b).work ≤ (n + 1) ^ 2 := by
  induction a with
  | base => cases b; rfl
  | @cons n u a ih =>
    cases b with
    | cons v b =>
      simp only [product, mix_work]
      nlinarith only [ih b]

theorem Cut.aff_work {n} (p : Cut n) (a : Aff (n + 1)) : (p.aff a).work ≤ n + 1 := by
  induction p with
  | first rhs => cases a; simp [aff, mix_work]
  | later p ih => cases a; simp only [aff]; apply Nat.add_le_add_right; exact ih _

theorem Cut.quad_work {n} (p : Cut n) (q : Quad (n + 1)) :
    (p.quad q).work ≤ 2 * (n + 1) ^ 2 + 1 := by
  induction p with
  | first rhs =>
    cases q with
    | row a r =>
      simp only [quad]
      nlinarith only [product_work rhs a, add_work (product rhs a).value r]
  | @later n p ih =>
    cases q with
    | row a r =>
      simp only [quad]
      nlinarith only [ih r, p.aff_work a]

theorem classify_work {n} (a : Aff n) : (classify a).work ≤ n + 1 := by
  induction a with
  | base => rfl
  | cons s a ih => cases s <;> simp [classify]; omega

private theorem next_work {n} (s : Shape n) (q : Quad n) (recurse : ∀ {m}, Quad m → Meter Answer)
    (rest : ℕ) (ih : ∀ {m}, m ≤ n → ∀ r : Quad m, (recurse r).work ≤ rest) :
    (s.next q recurse).work ≤ rest + (2 * (n + 1) ^ 2 + 2) := by
  cases s with
  | constant b => cases b <;> simp [Shape.next] <;> have := ih le_rfl q <;> omega
  | @cut k p =>
    have hr : (recurse (p.quad q).value).work ≤ rest := ih (Nat.le_succ k) _
    have hc := p.quad_work q
    have hp : (k + 1) ^ 2 ≤ (k + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    simp only [Shape.next]
    omega

private def stepBudget (N : ℕ) := 2 * (N + 1) ^ 2 + N + 6

private theorem run_work_up_to (fuel : ℕ) {n} (q : Quad n) (N : ℕ) (cap : n ≤ N) :
    (run fuel q).work ≤ 1 + n * stepBudget N := by
  induction fuel generalizing n with
  | zero =>
    cases q with
    | base => simp [run]
    | row => simp [run]
  | succ fuel ih =>
    cases q with
    | base => simp [run]
    | @row k a q =>
      have hk : k ≤ N := by omega
      have hs : ((classify a).value.next q (@run fuel)).work ≤
          1 + k * stepBudget N + (2 * (k + 1) ^ 2 + 2) := by
        apply next_work
        intro m hm r
        exact (ih r (hm.trans hk)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)
      have ha := classify_work a
      have hp : (k + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [run]
      change (classify a).work + ((classify a).value.next q (@run fuel)).work + 1 ≤ _
      rw [Nat.succ_mul k]
      unfold stepBudget at *
      omega

theorem solve_work {n} (q : Quad n) : (run n q).work ≤ 1 + n * (2 * (n + 1) ^ 2 + n + 6) :=
  run_work_up_to n q n le_rfl

theorem constant_work (n : ℕ) (b : Bool) : (constant n b).work = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constant, ih]

theorem basis_work (n : ℕ) (i : Fin n) : (basis n i).work = n + 1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨j, hj⟩ := i
    cases j <;> simp [basis, constant_work, ih]

theorem constantQuad_work (n : ℕ) (b : Bool) : (constantQuad n b).work ≤ 3 * (n + 1) ^ 2 := by
  simp only [constantQuad, constant_work]
  nlinarith only [product_work (constant n b).value (constant n b).value]

theorem Term.compile_work {n} (t : Term n) : t.compile.work ≤ 4 * (n + 1) ^ 2 := by
  cases t with
  | one => have := constantQuad_work n true; simp only [compile]; omega
  | linear i =>
    simp only [compile, basis_work]
    nlinarith only [product_work (basis n i).value (basis n i).value]
  | pair i j =>
    simp only [compile, basis_work]
    nlinarith only [product_work (basis n i).value (basis n j).value]

theorem load_work {n} (ts : List (Term n)) : (load ts).work ≤ (ts.length + 1) * (6 * (n + 1) ^ 2) := by
  induction ts with
  | nil => have := constantQuad_work n false; simp only [load, List.length_nil, Nat.one_mul]; omega
  | cons t ts ih =>
    have ht := t.compile_work
    have ha := add_work t.compile.value (load ts).value
    simp only [load, List.length_cons]
    rw [Nat.succ_mul (ts.length + 1)]
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    omega

/-- Work includes building the dense polynomial from the sparse list of monomials. -/
theorem evaluate_work {n} (ts : List (Term n)) :
    (evaluate ts).work ≤ (ts.length + 1) * (6 * (n + 1) ^ 2) +
      n * (2 * (n + 1) ^ 2 + n + 6) + 2 := by
  have hL := load_work ts
  have hR := solve_work (load ts).value
  simp only [evaluate]
  omega

def Aff.coefficientBits {n} : Aff n → ℕ
  | .base _ => 1
  | .cons _ a => a.coefficientBits + 1

def Quad.coefficientBits {n} : Quad n → ℕ
  | .base _ => 1
  | .row a q => a.coefficientBits + q.coefficientBits

theorem Aff.coefficient_bits {n} (a : Aff n) : a.coefficientBits = n + 1 := by
  induction a <;> simp_all [coefficientBits]

theorem Quad.coefficient_bits {n} (q : Quad n) : 2 * q.coefficientBits = n * (n + 1) + 2 := by
  induction q with
  | base => rfl
  | row a q ih => simp only [coefficientBits, Aff.coefficient_bits]; nlinarith only [ih]

def Answer.exponent : Answer → ℕ
  | .zero => 0
  | .power _ k => k

private theorem Answer.twice_exponent (r : Answer) : r.twice.exponent ≤ r.exponent + 1 := by
  cases r <;> simp [twice, exponent]

private theorem next_exponent {n} (s : Shape n) (q : Quad n) (recurse : ∀ {m}, Quad m → Meter Answer)
    (ih : ∀ {m}, m ≤ n → ∀ r : Quad m, (recurse r).value.exponent ≤ m) :
    (s.next q recurse).value.exponent ≤ n + 1 := by
  cases s with
  | constant b =>
    cases b with
    | false => exact (Answer.twice_exponent _).trans (Nat.add_le_add_right (ih le_rfl q) 1)
    | true => simp [Shape.next, Answer.exponent]
  | @cut k p =>
    have ht := (Answer.twice_exponent ((recurse (p.quad q).value).value)).trans
      (Nat.add_le_add_right (ih (Nat.le_succ _) (p.quad q).value) 1)
    simp only [Shape.next]
    omega

theorem run_exponent (fuel : ℕ) {n} (q : Quad n) : (run fuel q).value.exponent ≤ n := by
  induction fuel generalizing n with
  | zero => cases q <;> simp [run, Answer.exponent]
  | succ fuel ih =>
    cases q with
    | base => rfl
    | row a q => exact next_exponent _ _ _ (fun _ => ih)

/-- At most n+1 bits of magnitude are needed if the signed power is expanded. -/
theorem magnitude_bound {n} (q : Quad n) : (solve q).toInt.natAbs ≤ 2 ^ n := by
  have h : (solve q).exponent ≤ n := run_exponent n q
  cases e : solve q with
  | zero => simp [Answer.toInt]
  | power b k =>
    have hk : k ≤ n := by simpa [e, Answer.exponent] using h
    cases b <;> simpa [Answer.toInt, sign, Int.natAbs_pow] using Nat.pow_le_pow_right (by decide : 0 < 2) hk

private def scaleOK : Answer → ℕ → Prop
  | .zero, _ => True
  | .power _ e, n => n ≤ 2 * e

private theorem twice_scale (r : Answer) {k n : ℕ} (old : scaleOK r k) (removed : n ≤ k + 2) :
    scaleOK r.twice n := by
  cases r with
  | zero => trivial
  | power b e => simp only [scaleOK, Answer.twice] at old ⊢; omega

private theorem next_scale {n} (s : Shape n) (q : Quad n) (rec : ∀ {m}, Quad m → Meter Answer)
    (ih : ∀ {m}, m ≤ n → ∀ r : Quad m, scaleOK (rec r).value m) :
    scaleOK (s.next q rec).value (n + 1) := by
  cases s with
  | constant b =>
    cases b with
    | false => exact twice_scale _ (ih le_rfl q) (by omega)
    | true => trivial
  | cut p => exact twice_scale _ (ih (Nat.le_succ _) (p.quad q).value) le_rfl

private theorem run_scale (fuel : ℕ) {n} (q : Quad n) : scaleOK (run fuel q).value n := by
  induction fuel generalizing n with
  | zero => cases q <;> simp [run, scaleOK]
  | succ fuel ih =>
    cases q with
    | base => exact Nat.le_refl _
    | row a q => exact next_scale _ _ _ (fun _ => ih)

/-- A surviving factor of two pays for at most two eliminated variables. -/
theorem nonzero_exponent {n} (q : Quad n) {b : Bool} {e : ℕ} (result : solve q = .power b e) :
    (n + 1) / 2 ≤ e ∧ e ≤ n := by
  have low : scaleOK (solve q) n := run_scale n q
  have high : (solve q).exponent ≤ n := run_exponent n q
  simp only [result, scaleOK, Answer.exponent] at low high
  omega

theorem quadratic_divisibility {n} (q : Quad n) : (2 : ℤ) ^ ((n + 1) / 2) ∣ gap q := by
  rw [← solve_correct]
  cases result : solve q with
  | zero => exact dvd_zero _
  | power b e =>
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (nonzero_exponent q result).1) _

end PhysicalPnp.QuadraticPhase
