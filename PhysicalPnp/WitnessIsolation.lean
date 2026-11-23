import PhysicalPnp.PhaseResidue
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel

/-! Affine binary filters isolate an accepting assignment with one-sided
error. The arithmetic of the filter is over the two-element field. -/

namespace PhysicalPnp.WitnessIsolation

abbrev Input (n : ℕ) := Finset (Fin n)
abbrev Bucket (k : ℕ) := Fin k → ZMod 2
abbrev Seed (n k : ℕ) := (Fin n → Bucket k) × Bucket k

/-- Add the offset and exactly those columns selected by the input bits. -/
def hash {n k} (h : Seed n k) (x : Input n) : Bucket k :=
  h.2 + ∑ i ∈ x, h.1 i

private def hashHom {n} (k : ℕ) (x : Input n) : Seed n k →+ Bucket k where
  toFun h := hash h x
  map_zero' := by simp [hash]
  map_add' a b := by simp [hash, Finset.sum_add_distrib]; abel

private theorem onto_one {n} (k : ℕ) (x : Input n) : Function.Surjective (hashHom k x) := by
  intro u
  exact ⟨(0,u), by simp [hashHom, hash]⟩

private theorem onto_two {n} (k : ℕ) (x y : Input n) (xy : x ≠ y) :
    Function.Surjective ((hashHom k x).prod (hashHom k y)) := by
  have solve (a b : Input n) (ab : ¬ a ⊆ b) (u v : Bucket k) :
      ∃ h : Seed n k, hash h a = u ∧ hash h b = v := by
    obtain ⟨i, ia, ib⟩ := Finset.not_subset.mp ab
    refine ⟨(fun j => if i = j then u-v else 0, v), ?_, ?_⟩ <;> simp [hash, ia, ib]
  rintro ⟨u,v⟩
  by_cases sub : x ⊆ y
  · have rev : ¬ y ⊆ x := fun h => xy (Finset.Subset.antisymm sub h)
    obtain ⟨h, hy, hx⟩ := solve y x rev v u
    exact ⟨h, Prod.ext hx hy⟩
  · obtain ⟨h, hx, hy⟩ := solve x y sub u v
    exact ⟨h, Prod.ext hx hy⟩

/-- Arithmetic mean under the uniform distribution on a nonempty finite seed space. -/
def mean {H : Type*} [Fintype H] (f : H → ℚ) : ℚ := (∑ h, f h) / Fintype.card H

private theorem fiber_mean {H G : Type*} [AddGroup H] [Fintype H] [AddGroup G] [Fintype G]
    [DecidableEq G] (f : H →+ G) (onto : Function.Surjective f) (b : G) :
    mean (fun h => if f h = b then 1 else 0) = 1 / (Fintype.card G : ℚ) := by
  classical
  have eq (c : G) : Fintype.card {h : H // f h = c} = Fintype.card {h : H // f h = b} := by
    simpa only [Fintype.card_subtype, Finset.card_filter] using
      AddMonoidHom.card_fiber_eq_of_mem_range f (onto c) (onto b)
  have all := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at all
  simp_rw [eq] at all
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  have denom : (0:ℚ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have pos : (0:ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff denom.ne' pos.ne').mpr
  have cast := congrArg (fun z : ℕ => (z : ℚ)) all
  simpa [Fintype.card_subtype, mul_comm] using cast

@[simp] theorem bucket_card (k : ℕ) : Fintype.card (Bucket k) = 2^k := by
  simp [Bucket, Fintype.card_fun, ZMod.card]

theorem seed_bits (n k : ℕ) : Fintype.card (Seed n k) = 2^((n+1)*k) := by
  simp [Seed, Fintype.card_fun, Nat.succ_mul, pow_add, ← pow_mul, Nat.mul_comm k n]

theorem bucket_uniform {n k} (x : Input n) (u : Bucket k) :
    mean (fun h : Seed n k => if hash h x = u then 1 else 0) = 1/(2:ℚ)^k := by
  simpa [hashHom] using fiber_mean (hashHom k x) (onto_one k x) u

theorem pairwise_uniform {n k} (x y : Input n) (xy : x ≠ y) (u v : Bucket k) :
    mean (fun h : Seed n k => if hash h x = u ∧ hash h y = v then 1 else 0) = 1/((2:ℚ)^k)^2 := by
  simpa [hashHom, Prod.ext_iff, pow_two] using
    fiber_mean ((hashHom k x).prod (hashHom k y)) (onto_two k x y xy) (u,v)

def survivors {n k} (s : Finset (Input n)) (h : Seed n k) := s.filter fun x => hash h x = 0

def isolationRate {n} (s : Finset (Input n)) (k : ℕ) : ℚ :=
  mean fun h : Seed n k => if (survivors s h).card = 1 then 1 else 0

private theorem mean_sum {ι H : Type*} [Fintype H] (s : Finset ι) (f : ι → H → ℚ) :
    mean (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem mean_mono {H : Type*} [Fintype H] {f g : H → ℚ} (h : ∀ i, f i ≤ g i) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem mean_add {H : Type*} [Fintype H] (f g : H → ℚ) :
    mean (fun i => f i+g i) = mean f + mean g := by simp [mean, Finset.sum_add_distrib, add_div]

private def alone {n k} (s : Finset (Input n)) (x : Input n) (h : Seed n k) : ℚ :=
  if survivors s h = {x} then 1 else 0

private theorem sum_alone {n k} (s : Finset (Input n)) (h : Seed n k) :
    (∑ x ∈ s, alone s x h) = if (survivors s h).card = 1 then 1 else 0 := by
  by_cases one : (survivors s h).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp one
    have member : x ∈ s := Finset.mem_of_mem_filter _ (show x ∈ survivors s h by rw [hx]; simp)
    simp [alone, hx, member]
  · have bad (x : Input n) : survivors s h ≠ {x} := fun eq => one (by simp [eq])
    simp [alone, bad, one]

/-- If x survives, either it is the unique survivor or there is a distinct
surviving partner. The inequality counts all such partners. -/
private theorem single_bound {n k} (s : Finset (Input n)) {x : Input n} (hx : x ∈ s) (h : Seed n k) :
    (if hash h x = 0 then (1:ℚ) else 0) ≤ alone s x h +
      ∑ y ∈ s.erase x, if hash h x = 0 ∧ hash h y = 0 then 1 else 0 := by
  by_cases hit : hash h x = 0
  · rw [if_pos hit]
    by_cases single : survivors s h = {x}
    · simp [alone, single, hit, Finset.sum_nonneg]
    · have other : ∃ y ∈ s.erase x, hash h y = 0 := by
        by_contra! nobody
        apply single
        ext y
        by_cases eq : y = x
        · simp [survivors, eq, hx, hit]
        · simp only [survivors, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun p => (nobody y (Finset.mem_erase.mpr ⟨eq,p.1⟩) p.2).elim, fun p => (eq p).elim⟩
      obtain ⟨y, hy, hy0⟩ := other
      have lower := Finset.single_le_sum (f := fun z : Input n =>
        if hash h x = 0 ∧ hash h z = 0 then (1:ℚ) else 0)
        (fun z _ => by dsimp only; split <;> norm_num) hy
      simpa [alone, single, hit, hy0] using lower
  · simp [hit, alone]
    split <;> norm_num

theorem collision_bound {n} (s : Finset (Input n)) (k : ℕ) :
    (s.card:ℚ)/(2:ℚ)^k ≤ isolationRate s k + (s.card:ℚ)*(s.card-1 : ℕ)/((2:ℚ)^k)^2 := by
  have localBound (x : Input n) (hx : x ∈ s) :
      1/(2:ℚ)^k ≤ mean (alone s x : Seed n k → ℚ) + ((s.card-1 : ℕ):ℚ)/((2:ℚ)^k)^2 := by
    have h := mean_mono (single_bound (k := k) s hx)
    rw [bucket_uniform, mean_add, mean_sum] at h
    have terms : (∑ y ∈ s.erase x, mean (fun z : Seed n k =>
        if hash z x = 0 ∧ hash z y = 0 then 1 else 0)) =
        ∑ _y ∈ s.erase x, 1/((2:ℚ)^k)^2 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact pairwise_uniform x y (Finset.mem_erase.mp hy).1.symm 0 0
    rw [terms] at h
    simpa [Finset.card_erase_of_mem hx, mul_div_assoc] using h
  have bound := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib, ← mean_sum] at bound
  simp_rw [sum_alone] at bound
  simpa [isolationRate, mul_div_assoc] using bound

theorem isolation_nonneg {n} (s : Finset (Input n)) (k : ℕ) : 0 ≤ isolationRate s k := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun h _ => by split <;> norm_num

theorem at_scale {n} (s : Finset (Input n)) (k : ℕ)
    (lower : 2*s.card ≤ 2^k) (upper : 2^k ≤ 4*s.card) :
    1/8 ≤ isolationRate s k := by
  let N : ℚ := s.card
  let M : ℚ := (2:ℚ)^k
  have Mpos : 0 < M := by dsimp [M]; positivity
  have Npos : 0 ≤ N := by dsimp [N]; positivity
  have lo : 2*N ≤ M := by dsimp [N,M]; exact_mod_cast lower
  have hi : M ≤ 4*N := by dsimp [N,M]; exact_mod_cast upper
  have count := collision_bound s k
  change N/M ≤ isolationRate s k + N*((s.card-1:ℕ):ℚ)/M^2 at count
  have pred : ((s.card-1:ℕ):ℚ) ≤ N := by dsimp [N]; exact_mod_cast Nat.sub_le s.card 1
  have predRatio : ((s.card-1:ℕ):ℚ)/M ≤ 1/2 :=
    (div_le_div_iff₀ Mpos (by norm_num)).mpr (by linarith only [lo, pred])
  have loss := mul_le_mul_of_nonneg_left predRatio (div_nonneg Npos Mpos.le)
  have first : 1/8 ≤ N/(2*M) :=
    (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith only [hi])
  have second : N/(2*M) ≤ N/M - N*((s.card-1:ℕ):ℚ)/M^2 := by
    have ratio : N/M * (((s.card-1:ℕ):ℚ)/M) = N*((s.card-1:ℕ):ℚ)/M^2 := by ring
    rw [ratio] at loss
    rw [show N/(2*M) = (N/M)/2 by ring]
    linarith only [loss]
  linarith only [first, second, count]

def level (count : ℕ) := Nat.log 2 count + 2

theorem known_level {n} (s : Finset (Input n)) (nonempty : s.Nonempty) :
    level s.card ≤ n+2 ∧ 1/8 ≤ isolationRate s (level s.card) := by
  have cp := Finset.card_pos.mpr nonempty
  have bound : s.card ≤ 2^n := by simpa [Input] using s.card_le_univ
  have a := Nat.pow_log_le_self 2 cp.ne'
  have b := Nat.lt_pow_of_log_lt (Nat.one_lt_two) (Nat.lt_succ_self (Nat.log 2 s.card))
  have clock := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (a.trans bound)
  refine ⟨by unfold level; omega, at_scale s _ ?_ ?_⟩ <;> unfold level <;>
    rw [pow_add] <;> rw [pow_succ] at b <;> norm_num at * <;> omega

/-- Pick a level uniformly, then draw a uniform affine seed at that level. -/
def mixedRate {n} (s : Finset (Input n)) : ℚ :=
  (∑ j : Fin (n+3), isolationRate s j.val) / (n+3)

theorem unknown_level {n} (s : Finset (Input n)) (nonempty : s.Nonempty) :
    1/(8*((n:ℚ)+3)) ≤ mixedRate s := by
  obtain ⟨valid, rate⟩ := known_level s nonempty
  let j : Fin (n+3) := ⟨level s.card, by omega⟩
  have one := Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin (n+3) => isolationRate s l.val)
    (fun i _ => isolation_nonneg s i.val) (Finset.mem_univ j)
  change isolationRate s (level s.card) ≤ _ at one
  unfold mixedRate
  rw [← div_div]
  exact div_le_div_of_nonneg_right (rate.trans one) (by positivity)

def oddRate {n} (s : Finset (Input n)) (k : ℕ) : ℚ :=
  mean fun h : Seed n k => if (survivors s h).card % 2 = 1 then 1 else 0

theorem odd_of_isolation {n} (s : Finset (Input n)) (k : ℕ) : isolationRate s k ≤ oddRate s k := by
  apply mean_mono
  intro h
  by_cases one : (survivors s h).card = 1
  · simp [one]
  · simp only [if_neg one]
    split <;> norm_num

@[simp] theorem empty_never_odd (n k : ℕ) : oddRate (∅ : Finset (Input n)) k = 0 := by
  simp [oddRate, survivors, mean]

open Std.Sat

def asBits {n} (x : Input n) (i : Fin n) := decide (i ∈ x)

def fromBits {n} (a : Fin n → Bool) : Input n := Finset.univ.filter fun i => a i

@[simp] theorem asBits_fromBits {n} (a : Fin n → Bool) : asBits (fromBits a) = a := by
  funext i
  simp [asBits, fromBits]

@[simp] theorem fromBits_asBits {n} (x : Input n) : fromBits (asBits x) = x := by
  ext i
  simp [asBits, fromBits]

def modelSet {n} (f : CNF (Fin n)) : Finset (Input n) := Finset.univ.filter fun x => f.eval (asBits x)

def modelsEquiv {n} (f : CNF (Fin n)) : ParsimoniousCNF.Models f ≃ ↥(modelSet f) where
  toFun a := ⟨fromBits a.1, by simpa [modelSet] using a.2⟩
  invFun x := ⟨asBits x.1, (Finset.mem_filter.mp x.2).2⟩
  left_inv a := Subtype.ext (asBits_fromBits a.1)
  right_inv x := Subtype.ext (fromBits_asBits x.1)

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0
private def readBit (b : ZMod 2) : Bool := decide (b ≠ 0)

@[simp] private theorem bit_read (b : ZMod 2) : bit (readBit b) = b := by fin_cases b <;> decide
@[simp] private theorem read_zero : readBit 0 = false := rfl

private def partialHash {n k} (h : Seed n k) (x : Input n) (j : Fin k) (r : Fin (n+1)) : ZMod 2 :=
  h.2 j + ∑ i ∈ x.filter (fun v => v.val < r.val), h.1 i j

@[simp] private theorem prefix_zero {n k} (h : Seed n k) (x : Input n) (j : Fin k) :
    partialHash h x j 0 = h.2 j := by simp [partialHash]

@[simp] private theorem prefix_last {n k} (h : Seed n k) (x : Input n) (j : Fin k) :
    partialHash h x j (Fin.last n) = hash h x j := by
  simp [partialHash, hash, Finset.sum_apply]

private theorem prefix_next {n k} (h : Seed n k) (x : Input n) (j : Fin k) (i : Fin n) :
    partialHash h x j i.succ = partialHash h x j i.castSucc + (if i ∈ x then h.1 i j else 0) := by
  have split : x.filter (fun v => v.val < i.succ.val) =
      (if i ∈ x then {i} else ∅) ∪ x.filter (fun v => v.val < i.val) := by
    ext v
    by_cases vi : v = i
    · subst v; by_cases hi : i ∈ x <;> simp [hi]
    · have ne : v.val ≠ i.val := fun he => vi (Fin.ext he)
      by_cases hi : i ∈ x <;> simp [hi, vi, Fin.val_succ] <;> omega
  unfold partialHash
  rw [split]
  by_cases hi : i ∈ x <;> simp [hi, ← Finset.insert_eq, Finset.sum_insert, add_comm, add_left_comm]

abbrev Var (n k : ℕ) := Fin n ⊕ (Fin k × Fin (n+1))

private def running {n k} (j : Fin k) (r : Fin (n+1)) : Var n k := .inr (j,r)

private def canonical {n k} (h : Seed n k) (x : Input n) : Var n k → Bool :=
  Sum.elim (asBits x) fun jr => readBit (partialHash h x jr.1 jr.2)

private def step (b : ZMod 2) (previous input : Bool) : Bool :=
  readBit (bit previous + if input then b else 0)

private theorem canonical_next {n k} (h : Seed n k) (x : Input n) (j : Fin k) (i : Fin n) :
    canonical h x (running j i.succ) =
      step (h.1 i j) (canonical h x (running j i.castSucc)) (asBits x i) := by
  simp [canonical, running, step, prefix_next, asBits]

private def gate {α} (prev input next : α) (b : ZMod 2) : CNF α :=
  [[(prev,true), (input,true), (next,step b false false)],
   [(prev,true), (input,false), (next,step b false true)],
   [(prev,false), (input,true), (next,step b true false)],
   [(prev,false), (input,false), (next,step b true true)]]

private theorem gate_spec {α} (a : α → Bool) (u v w : α) (b : ZMod 2) :
    (gate u v w b).eval a = true ↔ a w = step b (a u) (a v) := by
  simp only [gate, CNF.eval_cons, CNF.Clause.eval_cons, CNF.eval_nil, CNF.Clause.eval_nil]
  cases a u <;> cases a v <;> simp

private def named {n k} (f : CNF (Fin n)) (h : Seed n k) : CNF (Var n k) :=
  f.relabel Sum.inl ++ LocalCNF.each fun j : Fin k =>
    [[(running j 0,readBit (h.2 j))], [(running j (Fin.last n), false)]] ++
      LocalCNF.each fun i : Fin n => gate (running j i.castSucc) (.inl i) (running j i.succ) (h.1 i j)

private theorem named_spec {n k} (f : CNF (Fin n)) (h : Seed n k) (a : Var n k → Bool) :
    (named f h).eval a = true ↔ f.eval (a ∘ Sum.inl) = true ∧
      ∀ j, (a (running j 0) = readBit (h.2 j) ∧ a (running j (Fin.last n)) = false) ∧
        ∀ i, a (running j i.succ) = step (h.1 i j) (a (running j i.castSucc)) (a (.inl i)) := by
  simp [named, LocalCNF.eval_each, gate_spec, and_assoc]

private theorem trace_unique {n k} (f : CNF (Fin n)) (h : Seed n k)
    (a : Var n k → Bool) (ok : (named f h).eval a = true) :
    a = canonical h (fromBits (a ∘ Sum.inl)) := by
  obtain ⟨_, checks⟩ := (named_spec f h a).mp ok
  funext v
  cases v with
  | inl i => change _ = asBits (fromBits (a ∘ Sum.inl)) i; rw [asBits_fromBits]; rfl
  | inr jr =>
    obtain ⟨j,r⟩ := jr
    change a (running j r) = _
    induction r using Fin.induction with
    | zero => simpa [canonical, running] using (checks j).1.1
    | succ i ih =>
      change a (running j i.succ) = canonical h (fromBits (a ∘ Sum.inl)) (running j i.succ)
      rw [(checks j).2 i, canonical_next, asBits_fromBits, ih]
      rfl

private theorem canonical_spec {n k} (f : CNF (Fin n)) (h : Seed n k) (x : Input n) :
    (named f h).eval (canonical h x) = true ↔ x ∈ survivors (modelSet f) h := by
  rw [named_spec]
  simp only [survivors, modelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨yes, checks⟩
    refine ⟨yes, ?_⟩
    funext j
    have last := (checks j).1.2
    simpa [canonical, running, readBit] using last
  · rintro ⟨yes, zero⟩
    exact ⟨yes, fun j => ⟨⟨by simp [canonical, running], by simp [canonical, running, zero]⟩,
      fun i => canonical_next h x j i⟩⟩

def numbering (n k : ℕ) : Var n k ≃ Fin (n+k*(n+1)) :=
  ((Equiv.refl (Fin n)).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Add a deterministic parity track in each row. Only the public formula
and the seed are needed to emit the result. -/
def filteredCNF {n k} (f : CNF (Fin n)) (h : Seed n k) : CNF (Fin (n+k*(n+1))) :=
  (named f h).relabel (numbering n k)

def filterModelsEquiv {n k} (f : CNF (Fin n)) (h : Seed n k) :
    ParsimoniousCNF.Models (filteredCNF f h) ≃ ↥(survivors (modelSet f) h) where
  toFun m := by
    let a := m.1 ∘ numbering n k
    have yes : (named f h).eval a = true := by simpa [filteredCNF, a] using m.2
    exact ⟨fromBits (a ∘ Sum.inl), (canonical_spec f h _).mp ((trace_unique f h a yes) ▸ yes)⟩
  invFun x := ⟨canonical h x.val ∘ (numbering n k).symm, by
    simpa [filteredCNF, Function.comp_def] using (canonical_spec f h x.val).mpr x.property⟩
  left_inv m := by
    apply Subtype.ext
    have yes : (named f h).eval (m.1 ∘ numbering n k) = true := by simpa [filteredCNF] using m.2
    have same := trace_unique f h _ yes
    funext i
    simpa [Function.comp_def] using (congrFun same ((numbering n k).symm i)).symm
  right_inv x := by
    apply Subtype.ext
    change fromBits _ = x.val
    simp [Function.comp_def, canonical]

theorem filter_records {n k} (f : CNF (Fin n)) (h : Seed n k) :
    LocalCNF.records (filteredCNF f h) ≤ LocalCNF.records f + k*(4+n*16) := by
  simp only [filteredCNF, named, LocalCNF.records_relabel, LocalCNF.records_append]
  apply Nat.add_le_add_left
  apply LocalCNF.records_each
  intro j
  rw [LocalCNF.records_append]
  apply Nat.add_le_add_left
  apply LocalCNF.records_each
  intro i
  rfl

theorem filtered_bit {n k} (f : CNF (Fin n)) (h : Seed n k) :
    let F := filteredCNF f h
    PhaseResidue.readBits (CubicEncoding.compile F) ((n+k*(n+1))+LocalCNF.records F) 1 =
      ((survivors (modelSet f) h).card : ℤ) % 2 := by
  dsimp only
  rw [PhaseResidue.cnf_low_bits, Fintype.card_congr (filterModelsEquiv f h), Fintype.card_coe, pow_one]

def observedBit {n k} (f : CNF (Fin n)) (h : Seed n k) : ℤ :=
  let F := filteredCNF f h
  PhaseResidue.readBits (CubicEncoding.compile F) ((n+k*(n+1))+LocalCNF.records F) 1

theorem observedBit_one {n k} (f : CNF (Fin n)) (h : Seed n k) :
    observedBit f h = 1 ↔ (survivors (modelSet f) h).card % 2 = 1 := by
  unfold observedBit
  rw [filtered_bit]
  exact_mod_cast Iff.rfl

/-- This probability assumes an exact one-bit residue evaluation for the
filtered CNF. Its only random choices are the level and the affine matrix. -/
def reportRate {n} (f : CNF (Fin n)) : ℚ :=
  (∑ j : Fin (n+3), mean (fun h : Seed n j.val => if observedBit f h = 1 then 1 else 0)) / (n+3)

theorem report_bound {n} (f : CNF (Fin n)) (yes : (modelSet f).Nonempty) :
    1/(8*((n:ℚ)+3)) ≤ reportRate f := by
  apply (unknown_level (modelSet f) yes).trans
  unfold mixedRate reportRate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  simpa only [observedBit_one, oddRate] using odd_of_isolation (modelSet f) j.val

theorem no_report {n} (f : CNF (Fin n)) (no : modelSet f = ∅) :
    ∀ k (h : Seed n k), observedBit f h = 0 := by
  intro k h
  unfold observedBit
  rw [filtered_bit, no]
  simp [survivors]

theorem modelSet_nonempty {n} (f : CNF (Fin n)) :
    (modelSet f).Nonempty ↔ ∃ a, f.eval a = true := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨asBits x, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨a, yes⟩
    exact ⟨fromBits a, by simpa [modelSet] using yes⟩

/-- Generate the complete verifier CNF from its raw input, draw one filter,
and ask for parity once. A no input gives zero under every filter. -/
theorem raw_decision (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let f := ParsimoniousCNF.verifierCNF V x w t
    let n := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    (Thermal.Accepts V x w t → 1/(8*((n:ℚ)+3)) ≤ reportRate f) ∧
    (¬ Thermal.Accepts V x w t → ∀ k (h : Seed n k), observedBit f h = 0) := by
  dsimp only
  let f := ParsimoniousCNF.verifierCNF V x w t
  have eq : (modelSet f).Nonempty ↔ Thermal.Accepts V x w t :=
    (modelSet_nonempty f).trans (ParsimoniousCNF.verifierCNF_sat_iff V x w t total)
  exact ⟨fun yes => report_bound f (eq.mpr yes),
    fun no => no_report f (Finset.not_nonempty_iff_eq_empty.mp (fun mem => no (eq.mp mem)))⟩

/-- An even nonzero count has zero raw parity. A public identity hash makes
exactly one of its two models survive. -/
theorem two_models_example :
    let f : CNF (Fin 1) := []
    let h : Seed 1 1 := (fun _ _ => 1, fun _ => 0)
    PhaseResidue.readBits (CubicEncoding.compile f) (1+LocalCNF.records f) 1 = 0 ∧
      observedBit f h = 1 ∧ isolationRate (modelSet f) 2 = 3/8 := by
  dsimp only
  rw [PhaseResidue.cnf_low_bits, observedBit_one]
  refine ⟨by decide, by decide, ?_⟩
  have tally : (Finset.univ.filter fun h : Seed 1 2 =>
      (survivors (modelSet ([] : CNF (Fin 1))) h).card = 1).card = 6 := by decide
  unfold isolationRate mean
  have count := congrArg (fun u : ℕ => (u:ℚ)) tally
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat] at count
  rw [count, seed_bits]
  norm_num

end PhysicalPnp.WitnessIsolation
