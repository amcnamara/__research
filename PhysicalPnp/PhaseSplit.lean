import PhysicalPnp.QuadraticPhaseCost
import PhysicalPnp.CubicEncoding

/-! Exact cubic phase evaluation given a set meeting the cubic monomials. -/

namespace PhysicalPnp.PhaseSplit

open QuadraticPhase
open scoped BigOperators

abbrev SplitVars (k n : ℕ) := Fin k ⊕ Fin n
abbrev Phase (k n : ℕ) := CubicEncoding.Phase (SplitVars k n)

/-- The left variables will be fixed by branching. -/
def free {k n} (m : List (SplitVars k n)) : List (Fin n) :=
  m.filterMap (Sum.elim (fun _ => none) some)

def Covered {k n} (p : Phase k n) : Prop := ∀ m ∈ p, (free m).length ≤ 2

instance {k n} (p : Phase k n) : Decidable (Covered p) :=
  decidable_of_iff (p.all (fun m => decide ((free m).length ≤ 2)) = true)
    (by simp [Covered, List.all_eq_true])

theorem covered_of_hits {k n} (p : Phase k n) (degree : CubicEncoding.degreeLE p 3)
    (hits : ∀ m ∈ p, m.length = 3 → ∃ i, Sum.inl i ∈ m) : Covered p := by
  intro m hm
  have le := degree m hm
  by_cases hlen : m.length ≤ 2
  · exact (List.length_filterMap_le _ m).trans hlen
  have three : m.length = 3 := by omega
  obtain ⟨i, hi⟩ := hits m hm three
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hi
  simp only [free, List.filterMap_append, List.filterMap_cons, Sum.elim_inl, List.length_append,
    List.length_cons] at *
  have ha := List.length_filterMap_le (f := Sum.elim (fun _ : Fin k => none) (@some (Fin n))) (l := a)
  have hb := List.length_filterMap_le (f := Sum.elim (fun _ : Fin k => none) (@some (Fin n))) (l := b)
  omega

def select {k n} (a : Bits k) : List (SplitVars k n) → Meter (Bool × List (Fin n))
  | [] => ⟨(true, []), 1⟩
  | .inl i :: m =>
    let r := select a m
    ⟨(a i && r.value.1, r.value.2), r.work + 1⟩
  | .inr j :: m =>
    let r := select a m
    ⟨(r.value.1, j :: r.value.2), r.work + 1⟩

theorem select_free {k n} (a : Bits k) (m : List (SplitVars k n)) :
    (select a m).value.2 = free m := by
  induction m with
  | nil => rfl
  | cons i m ih => cases i <;> simp [select, free, ih]

theorem select_work {k n} (a : Bits k) (m : List (SplitVars k n)) : (select a m).work = m.length + 1 := by
  induction m with
  | nil => rfl
  | cons i m ih => cases i <;> simp [select, ih]

theorem select_correct {k n} (a : Bits k) (b : Bits n) (m : List (SplitVars k n)) :
    ((select a m).value.1 && (select a m).value.2.all b) = m.all (Sum.elim a b) := by
  induction m with
  | nil => rfl
  | cons i m ih =>
    cases i <;> simp [select, ← ih, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

def toTerm {n} : (l : List (Fin n)) → l.length ≤ 2 → Term n
  | [], _ => .one
  | [i], _ => .linear i
  | [i,j], _ => .pair i j
  | _ :: _ :: _ :: _, h => False.elim (by simp at h)

theorem toTerm_eval {n} (l : List (Fin n)) (h : l.length ≤ 2) (b : Bits n) :
    (toTerm l h).eval b = l.all b := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨v, vs⟩⟩⟩
  · rfl
  · simp [toTerm, Term.eval]
  · simp [toTerm, Term.eval]
  · simp only [List.length_cons] at h; omega

/-- Read each monomial once in each branch. Terms with a false fixed factor vanish. -/
def active {k n} (a : Bits k) : (p : Phase k n) → Covered p → Meter (List (Term n))
  | [], _ => ⟨[], 1⟩
  | m :: p, ok =>
    let s := select a m
    let tail := active a p (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    let term := toTerm s.value.2 (by rw [select_free]; exact ok m List.mem_cons_self)
    ⟨if s.value.1 then term :: tail.value else tail.value, s.work + tail.work + 1⟩

theorem active_correct {k n} (a : Bits k) (p : Phase k n) (ok : Covered p) (b : Bits n) :
    (active a p ok).value.foldr (fun t z => (t.eval b).xor z) false =
      CubicEncoding.eval p (Sum.elim a b) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have ok' : Covered p := fun t ht => ok t (List.mem_cons_of_mem _ ht)
    have hm := select_correct a b m
    cases hs : (select a m).value.1 <;>
      simp [active, hs, ih ok', toTerm_eval, CubicEncoding.eval_cons, ← hm]

theorem active_length {k n} (a : Bits k) (p : Phase k n) (ok : Covered p) :
    (active a p ok).value.length ≤ p.length := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have ok' : Covered p := fun t ht => ok t (List.mem_cons_of_mem _ ht)
    have old := ih ok'
    cases h : (select a m).value.1 <;> simp [active, h] <;> omega

/-- Per-branch input units count the monomial and every literal occurrence. -/
def volume {α : Type} : List (List α) → ℕ
  | [] => 0
  | m :: p => m.length + 2 + volume p

theorem active_work {k n} (a : Bits k) (p : Phase k n) (ok : Covered p) :
    (active a p ok).work = volume p + 1 := by
  induction p with
  | nil => rfl
  | cons m p ih => simp only [active, volume, select_work, ih]; omega

private theorem sum_heads {k} (g : Bits (k + 1) → ℤ) :
    ∑ x, g x = (∑ x : Bits k, g (Fin.cons false x)) + ∑ x : Bits k, g (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp g, Fintype.sum_prod_type,
    Fintype.sum_bool]
  exact add_comm _ _

def branches : (k : ℕ) → (Bits k → Meter ℤ) → Meter ℤ
  | 0, leaf => leaf Fin.elim0
  | k + 1, leaf =>
    let low := branches k (fun b => leaf (Fin.cons false b))
    let high := branches k (fun b => leaf (Fin.cons true b))
    ⟨low.value + high.value, low.work + high.work + 1⟩

theorem branches_value (k : ℕ) (leaf : Bits k → Meter ℤ) :
    (branches k leaf).value = ∑ x, (leaf x).value := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    exact congrArg (fun a : Bits 0 => (leaf a).value) (Subsingleton.elim _ _)
  | succ k ih => rw [sum_heads]; simp [branches, ih]

theorem branches_work (k cap : ℕ) (leaf : Bits k → Meter ℤ) (h : ∀ a, (leaf a).work ≤ cap) :
    (branches k leaf).work + 1 ≤ 2 ^ k * (cap + 1) := by
  induction k with
  | zero => simpa [branches] using Nat.add_le_add_right (h Fin.elim0) 1
  | succ k ih =>
    have lo := ih (fun a => leaf (Fin.cons false a)) (fun _ => h _)
    have hi := ih (fun a => leaf (Fin.cons true a)) (fun _ => h _)
    simp only [branches, pow_succ]
    rw [Nat.mul_right_comm]
    omega

/-- Expand a signed power with one digit shift. The meter charges for each output bit. -/
def expand : Answer → Meter ℤ
  | .zero => ⟨0, 1⟩
  | .power b e =>
    let magnitude := Int.ofNat (1 <<< e)
    ⟨if b then -magnitude else magnitude, e + 2⟩

theorem expand_value (v : Answer) : (expand v).value = v.toInt := by
  cases v with
  | zero => rfl
  | power b e => cases b <;> simp [expand, Answer.toInt, QuadraticPhase.sign, Nat.shiftLeft_eq]

theorem expand_work (v : Answer) : (expand v).work ≤ v.exponent + 2 := by
  cases v <;> simp [expand, Answer.exponent]

def leaf {k n} (p : Phase k n) (ok : Covered p) (a : Bits k) : Meter ℤ :=
  let r := active a p ok
  let q := evaluate r.value
  let signed := expand q.value
  ⟨signed.value, r.work + q.work + signed.work + 1⟩

theorem leaf_correct {k n} (p : Phase k n) (ok : Covered p) (a : Bits k) :
    (leaf p ok a).value = ∑ b : Bits n, CubicEncoding.sign (CubicEncoding.eval p (Sum.elim a b)) := by
  simp only [leaf, expand_value, evaluate_correct, active_correct]
  rfl

theorem leaf_gap {k n} (p : Phase k n) (ok : Covered p) (a : Bits k) :
    (leaf p ok a).value = QuadraticPhase.gap (fromTerms (active a p ok).value) := by
  rw [leaf, expand_value]
  exact solve_correct _

def run {k n} (p : Phase k n) (ok : Covered p) : Meter ℤ := branches k (leaf p ok)

theorem run_correct {k n} (p : Phase k n) (ok : Covered p) : (run p ok).value = CubicEncoding.gap p := by
  simp only [run, branches_value, leaf_correct, CubicEncoding.gap]
  let e := (Equiv.sumArrowEquivProdArrow (Fin k) (Fin n) Bool).symm
  rw [← e.sum_comp (fun a => CubicEncoding.sign (CubicEncoding.eval p a)), Fintype.sum_prod_type]
  rfl

def branchBudget (n s units : ℕ) :=
  units + (s + 1) * (6 * (n + 1) ^ 2) + n * (2 * (n + 1) ^ 2 + n + 6) + n + 7

theorem run_work {k n} (p : Phase k n) (ok : Covered p) :
    (run p ok).work + 1 ≤ 2 ^ k * (branchBudget n p.length (volume p) + 1) := by
  apply branches_work
  intro a
  let ts := (active a p ok).value
  have hexp : (evaluate ts).value.exponent ≤ n := run_exponent n (load ts).value
  have he := expand_work (evaluate ts).value
  have hq := evaluate_work ts
  have hlen : ts.length ≤ p.length := active_length a p ok
  have hcost : (ts.length + 1) * (6 * (n + 1) ^ 2) ≤ (p.length + 1) * (6 * (n + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen)
  change (active a p ok).work + (evaluate ts).work + (expand (evaluate ts).value).work + 1 ≤ _
  rw [active_work]
  unfold branchBudget
  omega

theorem branches_magnitude (k bound : ℕ) (f : Bits k → Meter ℤ)
    (h : ∀ a, (f a).value.natAbs ≤ bound) :
    (branches k f).value.natAbs ≤ 2 ^ k * bound := by
  induction k with
  | zero => simpa [branches] using h Fin.elim0
  | succ k ih =>
    have lo := ih (fun x => f (Fin.cons false x)) (fun _ => h _)
    have hi := ih (fun x => f (Fin.cons true x)) (fun _ => h _)
    apply (Int.natAbs_add_le _ _).trans
    rw [pow_succ, Nat.mul_right_comm]
    omega

theorem run_magnitude {k n} (p : Phase k n) (ok : Covered p) :
    (run p ok).value.natAbs ≤ 2 ^ (k + n) := by
  rw [pow_add]
  apply branches_magnitude
  intro a
  simp only [leaf, expand_value]
  exact magnitude_bound (fromTerms (active a p ok).value)

theorem logarithmic_work {k n} (p : Phase k n) (ok : Covered p) (d S : ℕ) (positive : 0 < S)
    (smallCover : k ≤ d * S.log2) :
    (run p ok).work + 1 ≤ S ^ d * (branchBudget n p.length (volume p) + 1) := by
  apply (run_work p ok).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 2 ^ (S.log2 * d) := Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm] using smallCover)
    _ = (2 ^ S.log2) ^ d := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_log2 (by omega)).mp le_rfl) d

/-- A supplied permutation can put any chosen set of variables on the left. -/
theorem relabel_gap {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (p : CubicEncoding.Phase α) :
    CubicEncoding.gap (CubicEncoding.relabel e p) = CubicEncoding.gap p := by
  unfold CubicEncoding.gap
  apply Fintype.sum_equiv ((Equiv.arrowCongr e (Equiv.refl Bool)).symm)
  intro x
  rw [CubicEncoding.eval_relabel]
  rfl

private def allowance {k n} : ℕ → List (SplitVars k n) → Meter Bool
  | _, [] => ⟨true, 1⟩
  | r, .inl _ :: m => let next := allowance r m; ⟨next.value, next.work + 1⟩
  | 0, .inr _ :: _ => ⟨false, 1⟩
  | r + 1, .inr _ :: m => let next := allowance r m; ⟨next.value, next.work + 1⟩

private theorem allowance_spec {k n} (r : ℕ) (m : List (SplitVars k n)) :
    ((allowance r m).value = true ↔ (free m).length ≤ r) ∧ (allowance r m).work ≤ m.length + 1 := by
  induction m generalizing r with
  | nil => simp [allowance, free]
  | cons i m ih =>
    cases i with
    | inl i => simpa [allowance, free] using ih r
    | inr i =>
      cases r with
      | zero => simp [allowance, free]
      | succ r => simpa [allowance, free] using ih r

def validate {k n} : Phase k n → Meter Bool
  | [] => ⟨true, 1⟩
  | m :: p =>
    let first := allowance 2 m
    if first.value then
      let tail := validate p
      ⟨tail.value, first.work + tail.work + 1⟩
    else ⟨false, first.work + 1⟩

theorem validate_spec {k n} (p : Phase k n) :
    ((validate p).value = true ↔ Covered p) ∧ (validate p).work ≤ volume p + 1 := by
  induction p with
  | nil => simp [validate, Covered, volume]
  | cons m p ih =>
    have first := allowance_spec 2 m
    have hc : Covered (m :: p) ↔ (free m).length ≤ 2 ∧ Covered p := by simp [Covered]
    by_cases ok : (allowance 2 m).value = true
    · simp only [validate, if_pos ok, hc, first.1.mp ok, true_and, ih.1, iff_self, true_and, volume]
      omega
    · have large := mt first.1.mpr ok
      simp only [validate, if_neg ok, hc, large, false_and, Bool.false_eq_true, iff_self, true_and, volume]
      omega

private def tagMon {α β : Type} (f : α → β) : List α → Meter (List β)
  | [] => ⟨[], 1⟩
  | i :: m => let t := tagMon f m; ⟨f i :: t.value, t.work + 1⟩

private theorem tagMon_spec {α β : Type} (f : α → β) (m : List α) :
    (tagMon f m).value = m.map f ∧ (tagMon f m).work = m.length + 1 := by
  induction m <;> simp_all [tagMon]

private def tag {α β : Type} (f : α → β) : CubicEncoding.Phase α → Meter (CubicEncoding.Phase β)
  | [] => ⟨[], 1⟩
  | m :: p =>
    let first := tagMon f m
    let tail := tag f p
    ⟨first.value :: tail.value, first.work + tail.work + 1⟩

private theorem tag_spec {α β : Type} (f : α → β) (p : CubicEncoding.Phase α) :
    (tag f p).value = CubicEncoding.relabel f p ∧ (tag f p).work = volume p + 1 := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons m p ih =>
    constructor
    · change (tagMon f m).value :: (tag f p).value = m.map f :: CubicEncoding.relabel f p
      rw [(tagMon_spec f m).1, ih.1]
    · change (tagMon f m).work + (tag f p).work + 1 = m.length + 2 + volume p + 1
      rw [(tagMon_spec f m).2, ih.2]
      omega

theorem volume_relabel {α β : Type} (f : α → β) (p : CubicEncoding.Phase α) :
    volume (CubicEncoding.relabel f p) = volume p := by
  induction p <;> simp_all [volume, CubicEncoding.relabel]

/-- Executable entry point for untagged sparse input. A permutation lookup is one logical
operation per index. An invalid proposed hitting set is reported before branching. -/
def checked {α : Type} {k n} (e : α ≃ SplitVars k n) (p : CubicEncoding.Phase α) : Meter (Option ℤ) :=
  let tagged := tag e p
  let v := validate tagged.value
  if h : v.value = true then
    let result := run tagged.value ((validate_spec _).1.mp h)
    ⟨some result.value, tagged.work + v.work + result.work + 1⟩
  else ⟨none, tagged.work + v.work + 1⟩

theorem checked_correct {α : Type} [Fintype α] [DecidableEq α] {k n} (e : α ≃ SplitVars k n)
    (p : CubicEncoding.Phase α) (ok : Covered (CubicEncoding.relabel e p)) :
    (checked e p).value = some (CubicEncoding.gap p) := by
  have valid := (validate_spec _).1.mpr ok
  simp [checked, (tag_spec e p).1, valid, run_correct, relabel_gap]

theorem checked_rejects {α : Type} {k n} (e : α ≃ SplitVars k n) (p : CubicEncoding.Phase α)
    (bad : ¬ Covered (CubicEncoding.relabel e p)) : (checked e p).value = none := by
  have invalid := mt (validate_spec _).1.mp bad
  simp [checked, (tag_spec e p).1, invalid]

theorem checked_work {α : Type} {k n} (e : α ≃ SplitVars k n) (p : CubicEncoding.Phase α) :
    (checked e p).work ≤ 2 * (volume p + 1) + 2 ^ k * (branchBudget n p.length (volume p) + 1) + 1 := by
  have htag := tag_spec e p
  have hval := (validate_spec (CubicEncoding.relabel e p)).2
  rw [volume_relabel] at hval
  simp only [checked, htag.1, htag.2]
  split
  · next h =>
      let ok := (validate_spec _).1.mp h
      have hlen : (CubicEncoding.relabel e p).length = p.length := by simp [CubicEncoding.relabel]
      have hrun : (run (CubicEncoding.relabel e p) ok).work + 1 ≤
          2 ^ k * (branchBudget n p.length (volume p) + 1) :=
        (run_work _ ok).trans_eq (by rw [volume_relabel, hlen])
      change volume p + 1 + (validate (CubicEncoding.relabel e p)).work +
        (run (CubicEncoding.relabel e p) ok).work + 1 ≤ _
      omega
  · change volume p + 1 + (validate (CubicEncoding.relabel e p)).work + 1 ≤ _
    omega

theorem compiled_value {m k n} (f : Std.Sat.CNF (Fin m))
    (order : Fin (CubicEncoding.variableCount f) ≃ SplitVars k n)
    (ok : Covered (CubicEncoding.relabel order (CubicEncoding.compile f))) :
    (run (CubicEncoding.relabel order (CubicEncoding.compile f)) ok).value =
      2 ^ (LocalCNF.records f + 1) * (Fintype.card (ParsimoniousCNF.Models f) : ℤ) := by
  rw [run_correct, relabel_gap, CubicEncoding.compile_gap]

/-- Every compiler output places all gate and output multipliers after the data and gate bits. -/
def multiplierOrder {m} (f : Std.Sat.CNF (Fin m)) :
    Fin (CubicEncoding.variableCount f) ≃ SplitVars (LocalCNF.records f + 1) (m + LocalCNF.records f) :=
  let h : CubicEncoding.variableCount f = (m + LocalCNF.records f) + (LocalCNF.records f + 1) := by
    have := (CubicEncoding.compile_bounds f).1; omega
  (((finCongr h).trans (@finSumFinEquiv (m + LocalCNF.records f) (LocalCNF.records f + 1)).symm).trans
    (Equiv.sumComm _ _))

private theorem multiplier_left {m} (f : Std.Sat.CNF (Fin m)) (i : Fin (CubicEncoding.variableCount f))
    (high : m + LocalCNF.records f ≤ i.val) : ∃ j, multiplierOrder f i = Sum.inl j := by
  cases he : multiplierOrder f i with
  | inl j => exact ⟨j, rfl⟩
  | inr j =>
    have hpos : ((multiplierOrder f).symm (.inr j)).val = j.val := rfl
    have eqn := congrArg Fin.val ((multiplierOrder f).symm_apply_eq.mpr he.symm)
    rw [hpos] at eqn
    omega

theorem multiplier_covered {m} (f : Std.Sat.CNF (Fin m)) :
    Covered (CubicEncoding.relabel (multiplierOrder f) (CubicEncoding.compile f)) := by
  apply covered_of_hits
  · intro term ht
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp ht
    simpa using (CubicEncoding.compile_bounds f).2.2 old hold
  · intro term ht _
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, tail, rfl, hi, _⟩ := CubicEncoding.compile_layout f old hold
    obtain ⟨j, hj⟩ := multiplier_left f i hi
    exact ⟨j, by simp [hj]⟩

def compilerRun {m} (f : Std.Sat.CNF (Fin m)) : Meter ℤ :=
  run (CubicEncoding.relabel (multiplierOrder f) (CubicEncoding.compile f)) (multiplier_covered f)

theorem compiler_value {m} (f : Std.Sat.CNF (Fin m)) :
    (compilerRun f).value = 2 ^ (LocalCNF.records f + 1) * (Fintype.card (ParsimoniousCNF.Models f) : ℤ) :=
  compiled_value _ _ _

theorem verifier_value (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let f := ParsimoniousCNF.verifierCNF V x s p
    (compilerRun f).value = 2 ^ (LocalCNF.records f + 1) *
      (Fintype.card (Thermal.AcceptingCertificates V x s p) : ℤ) := by
  dsimp only
  rw [compiler_value, ParsimoniousCNF.model_count V x s p total]

private def disjunction : Std.Sat.CNF (Fin 2) := [[(0, true), (1, true)]]

/-- Fix original variable zero. It meets the only ternary monomial in this compiled disjunction. -/
def disjunctionPhase : Phase 1 8 := CubicEncoding.relabel finSumFinEquiv.symm
  (CubicEncoding.compile disjunction)

theorem disjunction_covered : Covered disjunctionPhase := by decide

private def inconsistent : Std.Sat.CNF (Fin 1) := [[(0, true)], [(0, false)]]

/-- Fix variable one after compiling the contradictory positive and negative unit clauses. -/
def inconsistentPhase : Phase 1 9 := CubicEncoding.relabel
  ((Equiv.swap (0 : Fin 10) 1).trans (@finSumFinEquiv 1 9).symm) (CubicEncoding.compile inconsistent)

theorem inconsistent_covered : Covered inconsistentPhase := by decide

example : (run disjunctionPhase disjunction_covered).value = 48 := by decide
example : (run inconsistentPhase inconsistent_covered).value = 0 := by decide

end PhysicalPnp.PhaseSplit
