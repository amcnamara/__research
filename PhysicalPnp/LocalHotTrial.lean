import PhysicalPnp.HotSampling
import PhysicalPnp.Padding

/-! Exact clause-local, short-circuit rejection sampling from a tape of fair bits. -/

namespace PhysicalPnp.LocalHotTrial

open Std.Sat
open HotReadout HotSampling

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Blocks (C b : ℕ) := Fin C → Bits b

private def first {C b : ℕ} (u : Blocks (C+1) b) := u 0

/-- Return the disjunction and the actual number of predicate probes. -/
def probe {α : Type} (test : α → Bool) : List α → Bool × ℕ
  | [] => (false,0)
  | x :: xs => if test x then (true,1) else
    let r := probe test xs
    (r.1,r.2+1)

theorem probe_value {α : Type} (test : α → Bool) (xs : List α) : (probe test xs).1 = xs.any test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [probe,h,ih]

theorem probe_bound {α : Type} (test : α → Bool) (xs : List α) : (probe test xs).2 ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [probe,h,ih]

private theorem probe_map {α β : Type} (p : β → Bool) (g : α → β) (xs : List α) :
    probe p (xs.map g) = probe (p ∘ g) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p (g x) <;> simp [probe,h,ih,Function.comp_def]

private theorem digit_sum (b : ℕ) : (∑ u : Bits b, (probe u (List.finRange b)).2) + 2 = 2 * 2 ^ b := by
  induction b with
  | zero => simp [probe]
  | succ b ih =>
    have split (f : Bits (b+1) → ℕ) : (∑ x, f x) =
        (∑ x : Bits b, f (Fin.cons true x)) + ∑ x : Bits b, f (Fin.cons false x) := by
      rw [← (Fin.consEquiv (fun _ : Fin (b+1) => Bool)).sum_comp f,
        Fintype.sum_prod_type,Fintype.sum_bool]
      rfl
    rw [split]
    simp only [List.finRange_succ,probe,Fin.cons_zero,if_true,Bool.false_eq_true,if_false,probe_map]
    have tail (x : Bits b) : Fin.cons false x ∘ Fin.succ = x := by funext i; simp
    simp only [tail,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ]
    change 2^b + ((∑ x : Bits b, (probe x (List.finRange b)).2) + 2^b) + 2 = 2 * (2^b*2)
    omega

/-- A visited violated clause uses fewer than two digit probes on average for a fresh fair block. -/
theorem expected_digit_reads (b : ℕ) :
    uniform (fun u : Bits b => ((probe u (List.finRange b)).2 : ℚ)) = 2 - 2/(2:ℚ)^b := by
  have sum : (∑ u : Bits b, ((probe u (List.finRange b)).2 : ℚ)) + 2 = 2 * (2:ℚ)^b := by
    exact_mod_cast digit_sum b
  simp only [uniform,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  linarith

structure Result where
  accept : Bool
  literalReads : ℕ
  digitReads : ℕ
  deriving Repr

def clauseTrial {d b : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) (u : Bits b) : Result :=
  let lit := probe (fun p => a p.1 == p.2) c
  if lit.1 then ⟨true, lit.2, 0⟩ else
    let digit := probe u (List.finRange b)
    ⟨digit.1, lit.2, digit.2⟩

def trial {d b : ℕ} : (f : CNF (Fin d)) → Bits d → Blocks f.length b → Result
  | [], _, _ => ⟨true,0,0⟩
  | c :: cs, a, u =>
    let head := clauseTrial c a (first u)
    if head.accept then
      let rest := trial cs a (Fin.tail u)
      ⟨rest.accept, head.literalReads + rest.literalReads, head.digitReads + rest.digitReads⟩
    else head

def allowed {d b : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) : Finset (Bits b) :=
  if c.eval a then Finset.univ else Finset.univ.erase (fun _ => false)

private theorem lit_value {d : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) :
    (probe (fun p => a p.1 == p.2) c).1 = c.eval a := probe_value ..

private theorem digit_value {b : ℕ} (u : Bits b) :
    (probe u (List.finRange b)).1 = true ↔ u ≠ fun _ => false := by
  rw [probe_value, List.any_eq_true]
  simp only [List.mem_finRange, true_and, Function.ne_iff, Bool.not_eq_false]

theorem local_correct {d b : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) (u : Bits b) :
    (clauseTrial c a u).accept = true ↔ u ∈ allowed c a := by
  cases h : c.eval a <;> simp [clauseTrial,lit_value,h,allowed,digit_value]

private theorem local_cost {d b : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) (u : Bits b) :
    (clauseTrial c a u).literalReads ≤ c.length ∧ (clauseTrial c a u).digitReads ≤ if c.eval a then 0 else b := by
  have lit := probe_bound (fun p => a p.1 == p.2) c
  have dig := probe_bound u (List.finRange b)
  cases h : c.eval a <;> simp_all [clauseTrial,lit_value]

private theorem violation_step {d : ℕ} (c : CNF.Clause (Fin d)) (f : CNF (Fin d)) (a : Bits d) :
    violations (c :: f) a = violations f a + if c.eval a then 0 else 1 := by
  cases h : c.eval a <;> simp [violations,h]

theorem trial_cost {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) (u : Blocks f.length b) :
    (trial f a u).literalReads ≤ Padding.literalCount f ∧ (trial f a u).digitReads ≤ b * violations f a := by
  induction f with
  | nil => simp [trial,Padding.literalCount,violations]
  | cons c f ih =>
    have tail := ih (Fin.tail u)
    obtain ⟨lit,dig⟩ := local_cost c a (first u)
    have len : Padding.literalCount (c::f) = c.length + Padding.literalCount f := rfl
    rw [len, violation_step, Nat.mul_add]
    cases sat : c.eval a <;> cases hit : (clauseTrial c a (first u)).accept <;>
      simp only [trial, hit, sat, Bool.false_eq_true, if_false, if_true, Nat.mul_zero, Nat.mul_one] at * <;> omega

def accepted {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) : Finset (Blocks f.length b) :=
  Fintype.piFinset (fun i => allowed (f.get i) a)

theorem trial_correct {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) (u : Blocks f.length b) :
    (trial f a u).accept = true ↔ u ∈ accepted f a := by
  induction f with
  | nil =>
    simp only [trial,accepted,Fintype.mem_piFinset,true_iff]
    exact fun i => i.elim0
  | cons c f ih =>
    have product : u ∈ accepted (c::f) a ↔ first u ∈ allowed c a ∧ Fin.tail u ∈ accepted f a := by
      simp only [accepted,Fintype.mem_piFinset,List.length_cons,Fin.forall_fin_succ,List.get_cons_zero]
      rfl
    rw [product, ← local_correct, ← ih (Fin.tail u)]
    cases hit : (clauseTrial c a (first u)).accept <;> simp [trial,hit]

private theorem local_card {d b : ℕ} (c : CNF.Clause (Fin d)) (a : Bits d) :
    (allowed (b := b) c a).card = if c.eval a then 2^b else 2^b-1 := by
  cases h : c.eval a <;> simp [allowed,h,Bits]

theorem accepted_count {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) :
    (accepted (b := b) f a).card = tickets (2^b) f.length (violations f a) := by
  simp only [accepted,Fintype.card_piFinset]
  induction f with
  | nil => simp [violations,tickets]
  | cons c f ih =>
    apply (Fin.prod_univ_succ (fun i : Fin (f.length+1) => (allowed (b := b) ((c :: f).get i) a).card)).trans
    change (allowed (b := b) c a).card * (∏ i : Fin f.length, (allowed (b := b) (f.get i) a).card) = _
    rw [ih,local_card,violation_step]
    have le := violations_le f a
    cases hc : c.eval a
    · simp only [hc, Bool.false_eq_true, if_false, tickets, List.length_cons, Nat.add_sub_add_right, pow_succ]
      ring
    · have diff : f.length + 1 - violations f a = (f.length - violations f a)+1 := by omega
      simp only [hc, if_true, tickets, Nat.add_zero, List.length_cons, diff, pow_succ]
      ring

def acceptance {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) : ℚ :=
  uniform (fun u : Blocks f.length b => if (trial f a u).accept then 1 else 0)

private theorem conditional_score {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) (score : ℚ) :
    uniform (fun u : Blocks f.length b => if (trial f a u).accept then score else 0) =
      fugacity (2^b) ^ violations f a * score := by
  have eq : Finset.univ.filter (fun u : Blocks f.length b => (trial f a u).accept) = accepted f a := by
    ext u
    simp [trial_correct]
  rw [uniform, ← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, accepted_count,
    tickets_eq (violations_le f a) (pow_pos (by decide) b)]
  simp only [Blocks,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem acceptance_exact {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) :
    acceptance (b := b) f a = (1-1/(2:ℚ)^b) ^ violations f a := by
  simpa [acceptance,fugacity_eq (pow_pos (by decide : 0 < 2) b)] using conditional_score (b := b) f a 1

def weight {d : ℕ} (f : CNF (Fin d)) (b : ℕ) (g : Bits d → ℚ) : ℚ :=
  uniform (fun a => uniform (fun u : Blocks f.length b => if (trial f a u).accept then g a else 0))

theorem global_acceptance {d : ℕ} (f : CNF (Fin d)) (b : ℕ) :
    weight f b (fun _ => 1) = rate (violations f) (2^b) := by
  simp [weight,conditional_score,rate]

/-- Every observable g has the Gibbs expectation on an accepted proposal. -/
theorem accepted_law {d : ℕ} (f : CNF (Fin d)) {b : ℕ} (nonzero : 0 < b) (g : Bits d → ℚ) :
    weight f b g / weight f b (fun _ => 1) = thermal (violations f) (2^b) g := by
  have qbig : 1 < 2^b := one_lt_pow₀ (by decide) nonzero.ne'
  have zpos : 0 < fugacity (2^b) := by
    unfold fugacity
    exact div_pos (by exact_mod_cast (show 0 < 2^b-1 by omega)) (by positivity)
  have zne := (Gibbs.partition_pos (violations f) zpos).ne'
  have card : (Fintype.card (Bits d) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [weight]
  simp_rw [conditional_score]
  simp only [mul_one,uniform,thermal]
  unfold Gibbs.partition at zne ⊢
  field_simp

def blocksEquiv (C b : ℕ) : Bits (C*b) ≃ Blocks C b where
  toFun t i j := t (finProdFinEquiv (i,j))
  invFun u p := u (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv t := by funext p; exact congrArg t (finProdFinEquiv.apply_symm_apply p)
  right_inv u := by funext i j; simp

def splitTape (d C b : ℕ) : Bits (d+C*b) ≃ Bits d × Blocks C b :=
  (Fin.appendEquiv d (C*b)).symm.trans ((Equiv.refl _).prodCongr (blocksEquiv C b))

/-- The random tape contains all d declared assignment bits, including unused coordinates. -/
def propose {d : ℕ} (f : CNF (Fin d)) (b : ℕ) (t : Bits (d+f.length*b)) : Option (Bits d) :=
  let data := splitTape d f.length b t
  if (trial f data.1 data.2).accept then some data.1 else none

def report {d : ℕ} (g : Bits d → ℚ) : Option (Bits d) → ℚ
  | some x => g x
  | none => 0

/-- A single uniform tape has the independent assignment-and-digit distribution used in the law. -/
theorem tape_weight {d : ℕ} (f : CNF (Fin d)) (b : ℕ) (g : Bits d → ℚ) :
    uniform (fun t => report g (propose f b t)) = weight f b g := by
  let e := splitTape d f.length b
  let obs (z : Bits d × Blocks f.length b) : ℚ := if (trial f z.1 z.2).accept then g z.1 else 0
  have eval (t) : report g (propose f b t) = obs (e t) := by
    dsimp [propose,obs,e]
    split <;> rfl
  simp only [eval,uniform]
  rw [e.sum_comp, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type]
  simp only [weight,uniform,obs,Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul]
  ring

theorem tape_gibbs {d : ℕ} (f : CNF (Fin d)) {b : ℕ} (nonzero : 0 < b) (g : Bits d → ℚ) :
    uniform (fun t => report g (propose f b t)) / uniform (fun t => report (fun _ => 1) (propose f b t)) =
      thermal (violations f) (2^b) g := by
  rw [tape_weight,tape_weight,accepted_law f nonzero]

theorem calibrated_half {d : ℕ} (f : CNF (Fin d)) (w k : ℕ) :
    1/2 ≤ uniform (fun t => report (fun _ => 1) (propose f (bits w k f.length) t)) := by
  rw [tape_weight,global_acceptance]
  exact half_rate _ (violations_le f) w k

/-- Charge all d assignment bits, one visit per clause, and the actual literal and digit probes. -/
theorem proposal_cost {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) (u : Blocks f.length b) :
    d + f.length + (trial f a u).literalReads + (trial f a u).digitReads ≤
      d + f.length + Padding.literalCount f + b*f.length := by
  obtain ⟨lit,dig⟩ := trial_cost f a u
  have cap := dig.trans (Nat.mul_le_mul_left b (violations_le f a))
  omega

theorem polynomial_work {d b : ℕ} (f : CNF (Fin d)) (a : Bits d) (u : Blocks f.length b) :
    d + f.length + (trial f a u).literalReads + (trial f a u).digitReads ≤
      (b+1)*(d + f.length + Padding.literalCount f) := by
  apply (proposal_cost f a u).trans
  nlinarith [Nat.zero_le (b*d),Nat.zero_le (b*Padding.literalCount f)]

example :
    let f : CNF (Fin 2) := [[(0,true)]]
    (Finset.univ.filter (fun t : Bits 4 => (propose f 2 t).isSome)).card = 14 ∧
    (Finset.univ.filter (fun t : Bits 4 => ((propose f 2 t).map (fun a => a 0)).getD false)).card = 8 ∧
    (Finset.univ.filter (fun t : Bits 4 => ((propose f 2 t).map (fun a => a 1)).getD false)).card = 7 := by
  decide

end PhysicalPnp.LocalHotTrial
