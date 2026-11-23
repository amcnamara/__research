import PhysicalPnp.ReferencePrecision
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Executable continued-fraction decoding of an approximate marginal. -/
namespace PhysicalPnp.RationalReconstruction

/-- The positive-denominator rows of Euclid's algorithm, including its final exact quotient. -/
def quotients (a b : ℕ) : List ℕ :=
  if _h : b = 0 then [] else a / b :: quotients b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

private theorem log_drop {s b : ℕ} (hs : 0 < s) (h : 2*s ≤ b) :
    s.log2 + 1 ≤ b.log2 := by
  apply (Nat.le_log2 (by omega : b ≠ 0)).2
  rw [pow_succ, Nat.mul_comm]
  exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le hs.ne')).trans h

/-- Two Euclidean rows at least halve the denominator. -/
theorem quotient_steps (a b : ℕ) : (quotients a b).length ≤ 2*b.log2 + 1 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · simp [quotients, hb]
    have bpos := Nat.pos_of_ne_zero hb
    have rlt := Nat.mod_lt a bpos
    rw [quotients, dif_neg hb, List.length_cons]
    by_cases hr : a % b = 0
    · simp [hr, quotients]
    have rpos := Nat.pos_of_ne_zero hr
    have slt := Nat.mod_lt b rpos
    rw [quotients, dif_neg hr, List.length_cons]
    have s_lt_b := slt.trans rlt
    have tail := ih _ s_lt_b (a % b)
    have quotient_pos := Nat.div_pos rlt.le rpos
    have prod := Nat.mul_le_mul_left (a % b) quotient_pos
    have sum := Nat.mod_add_div b (a % b)
    simp only [Nat.mul_one] at prod
    by_cases hs : b % (a % b) = 0
    · simp [hs, quotients]
      have := log_drop (s := 1) (by decide) (by omega : 2*1 ≤ b)
      omega
    · have drop := log_drop (Nat.pos_of_ne_zero hs) (show 2*(b % (a%b)) ≤ b by omega)
      omega

abbrev Pair := ℕ × ℕ

private def liftPair (k : ℕ) (v : Pair) : Pair := (k*v.1 + v.2, v.1)

private def nested : List ℕ → List Pair
  | [] => []
  | k :: ks => (k, 1) :: (nested ks).map (liftPair k)

def value (v : Pair) : ℚ := (v.1 : ℚ) / v.2

/-- Columns of the current convergent matrix. -/
structure Frame where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def Frame.act (f : Frame) (v : Pair) : Pair :=
  (f.a*v.1 + f.b*v.2, f.c*v.1 + f.d*v.2)

def Frame.step (f : Frame) (k : ℕ) : Frame :=
  ⟨f.a*k + f.b, f.a, f.c*k + f.d, f.c⟩

private theorem Frame.step_act (f : Frame) (k : ℕ) (v : Pair) :
    (f.step k).act v = f.act (liftPair k v) := by
  apply Prod.ext <;> dsimp [act, step, liftPair] <;> ring

/-- A single forward scan. Each quotient costs one matrix update of two multiply-adds. -/
def scan (f : Frame) : List ℕ → List Pair
  | [] => []
  | k :: ks =>
    let next := f.step k
    (next.a, next.c) :: scan next ks

private theorem scan_spec (f : Frame) (ks : List ℕ) :
    scan f ks = (nested ks).map f.act := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    have act_eq : (f.step k).act = f.act ∘ liftPair k := funext (f.step_act k)
    simp only [scan, nested, ih, List.map_cons, List.map_map, act_eq]
    simp [Frame.step, Frame.act]

def convergents (a b : ℕ) := scan ⟨1, 0, 0, 1⟩ (quotients a b)

private theorem convergents_eq (a b : ℕ) : convergents a b = nested (quotients a b) := by
  have act_eq : (Frame.mk 1 0 0 1).act = id := by
    funext v
    simp [Frame.act]
  simp [convergents, scan_spec, act_eq]

theorem convergent_count (a b : ℕ) : (convergents a b).length ≤ 2*b.log2 + 1 := by
  have lengths (f : Frame) (ks : List ℕ) : (scan f ks).length = ks.length := by
    induction ks generalizing f <;> simp [scan, *]
  rw [convergents, lengths]
  exact quotient_steps a b

private theorem nested_bounds (a b : ℕ) (hb : 0 < b) (v : Pair)
    (hv : v ∈ nested (quotients a b)) :
    v.1 ≤ a ∧ v.2 ≤ b ∧ 0 < v.2 ∧ (b ≤ a → 0 < v.1) := by
  induction b using Nat.strong_induction_on generalizing a v with
  | h b ih =>
    rw [quotients, dif_neg hb.ne', nested] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨Nat.div_le_self .., hb, Nat.zero_lt_one, fun ha => Nat.div_pos ha hb⟩
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    have r : 0 < a % b := by
      rcases (a%b).eq_zero_or_pos with z | z
      · simp [z, quotients, nested] at hw
      · exact z
    have rlt := Nat.mod_lt a hb
    obtain ⟨wn, wd, _, wp⟩ := ih _ rlt b r w hw
    have wn_pos := wp rlt.le
    refine ⟨?_, wn, wn_pos, ?_⟩
    · calc
        (a/b)*w.1 + w.2 ≤ (a/b)*b + a%b := Nat.add_le_add (Nat.mul_le_mul_left _ wn) wd
        _ = a := by simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div a b
    · intro ha
      exact Nat.add_pos_left (Nat.mul_pos (Nat.div_pos ha hb) wn_pos) _

/-- Every computed numerator and denominator fits in the corresponding original input. -/
theorem convergent_bounds (a b : ℕ) (hb : 0 < b) (v : Pair) (hv : v ∈ convergents a b) :
    v.1 ≤ a ∧ v.2 ≤ b ∧ 0 < v.2 := by
  rw [convergents_eq] at hv
  obtain ⟨hn, hd, hp, _⟩ := nested_bounds a b hb v hv
  exact ⟨hn, hd, hp⟩

private theorem lift_value (k : ℕ) (v : Pair) (hn : 0 < v.1) (hd : 0 < v.2) :
    value (liftPair k v) = k + (value v)⁻¹ := by
  have hp : (0:ℚ) < v.1 := by exact_mod_cast hn
  have hq : (0:ℚ) < v.2 := by exact_mod_cast hd
  simp only [value, liftPair, Nat.cast_add, Nat.cast_mul, inv_div]
  field_simp

private theorem floor_fraction (a b : ℕ) (hb : 0 < b) :
    ⌊(a:ℝ) / b⌋ = ((a/b:ℕ):ℤ) := by
  apply Int.floor_eq_iff.mpr
  have pos : (0:ℝ) < b := by exact_mod_cast hb
  push_cast
  constructor
  · apply (le_div_iff₀ pos).2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ pos).2
    simpa only [mul_comm] using (show (a:ℝ) < (b:ℝ) * ((a/b:ℕ) + 1) by
      exact_mod_cast Nat.lt_mul_div_succ a hb)

private theorem contains_convergent (n a b : ℕ) (hb : 0 < b) :
    ∃ v ∈ nested (quotients a b), value v = ((a:ℝ)/b).convergent n := by
  induction n generalizing a b with
  | zero =>
    rw [quotients, dif_neg hb.ne', nested]
    exact ⟨(a/b,1), List.mem_cons_self, by
      simp only [value, Nat.cast_one, div_one, Real.convergent_zero, floor_fraction a b hb,
        Int.cast_natCast]⟩
  | succ n ih =>
    rw [quotients, dif_neg hb.ne', nested, Real.convergent_succ, floor_fraction a b hb,
      Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
    by_cases r : a % b = 0
    · exact ⟨(a/b,1), List.mem_cons_self, by
        simp only [r, Nat.cast_zero, div_zero, Real.convergent_of_zero, inv_zero, add_zero,
          value, Nat.cast_one, div_one, Int.cast_natCast]⟩
    have rlt := Nat.mod_lt a hb
    have rpos := Nat.pos_of_ne_zero r
    obtain ⟨w, hw, eq⟩ := ih b (a%b) rpos
    obtain ⟨_, _, wd, wp⟩ := nested_bounds b (a%b) rpos w hw
    refine ⟨liftPair (a/b) w, List.mem_cons_of_mem _ (List.mem_map_of_mem hw), ?_⟩
    rw [lift_value _ _ (wp rlt.le) wd, eq]
    simp only [Int.cast_natCast]

def radius (K : ℕ) : ℚ := 1 / (2*(K:ℚ)^2)

/-- Endpoints cover exact ties in Legendre's strict hypothesis. -/
def choices (K : ℕ) (y : ℚ) : List ℚ :=
  (convergents y.num.natAbs y.den).map value ++ [y - radius K, y + radius K]

def admissible (K : ℕ) (y x : ℚ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ K ∧ |x-y| ≤ radius K

instance (K : ℕ) (y x : ℚ) : Decidable (admissible K y x) := by
  unfold admissible
  infer_instance

/-- The first admissible convergent or endpoint, or none if the window is empty. -/
def decode (K : ℕ) (y : ℚ) : Option ℚ := (choices K y).find? (fun x => decide (admissible K y x))

theorem choice_count (K : ℕ) (y : ℚ) : (choices K y).length ≤ 2*y.den.log2+3 := by
  simp only [choices, List.length_append, List.length_map, List.length_cons, List.length_nil]
  have := convergent_count y.num.natAbs y.den
  omega

private theorem abs_ratio (y : ℚ) : (y.num.natAbs:ℝ) / y.den = |(y:ℝ)| := by
  rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg (show (0:ℝ) ≤ y.den from Nat.cast_nonneg _)]

private theorem strict_mem {K : ℕ} {y x : ℚ} (hx : 0 ≤ x) (hd : x.den ≤ K)
    (near : |x-y| < radius K) : x ∈ (convergents y.num.natAbs y.den).map value := by
  have xnonneg : (0:ℝ) ≤ x := by exact_mod_cast hx
  have e : |(x:ℝ)-(y:ℝ)| < 1/(2*(K:ℝ)^2) := by
    have lifted : ((|x-y|:ℚ):ℝ) < ((radius K:ℚ):ℝ) := Rat.cast_lt.mpr near
    simpa [radius] using lifted
  have p : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have leK : (x.den:ℝ) ≤ K := by exact_mod_cast hd
  have e' : abs (abs (y:ℝ) - (x:ℝ)) < 1/(2*(x.den:ℝ)^2) := by
    have rev := abs_abs_sub_abs_le_abs_sub (y:ℝ) (x:ℝ)
    rw [abs_of_nonneg xnonneg, abs_sub_comm (y:ℝ) (x:ℝ)] at rev
    refine (rev.trans_lt e).trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    gcongr
  obtain ⟨j, eq⟩ := Real.exists_rat_eq_convergent e'
  obtain ⟨v, hv, val⟩ := contains_convergent j y.num.natAbs y.den y.den_pos
  rw [abs_ratio, ← eq] at val
  rw [convergents_eq]
  exact List.mem_map.mpr ⟨v, hv, val⟩

theorem admissible_mem {K : ℕ} {y x : ℚ} (h : admissible K y x) : x ∈ choices K y := by
  obtain ⟨xnn, _, hd, near⟩ := h
  rcases near.lt_or_eq with strict | boundary
  · exact List.mem_append_left _ (strict_mem xnn hd strict)
  · apply List.mem_append_right
    rcases eq_or_eq_neg_of_abs_eq boundary with e | e
    · have : x = y + radius K := by linarith
      simp [this]
    · have : x = y - radius K := by linarith
      simp [this]

theorem decode_sound {K : ℕ} {y x : ℚ} (h : decode K y = some x) : admissible K y x :=
  of_decide_eq_true (List.find?_some (p := fun v => decide (admissible K y v)) h)

theorem decode_none_iff (K : ℕ) (y : ℚ) : decode K y = none ↔ ∀ x, ¬admissible K y x := by
  rw [decode, List.find?_eq_none]
  constructor
  · intro h x hx
    exact h x (admissible_mem hx) (decide_eq_true hx)
  · intro h x _
    simpa using h x

private theorem same_den_spacing {x y : ℚ} (ne : x ≠ y) (equal : x.den = y.den) :
    1/(x.den:ℚ) ≤ |x-y| := by
  have pos : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have eq : (x-y)*(x.den:ℚ) = ((x.num-y.num:ℤ):ℚ) := by
    rw [sub_mul, Rat.mul_den_eq_num, equal, Rat.mul_den_eq_num, Int.cast_sub]
  have kn : x.num-y.num ≠ 0 := by
    intro z
    have h := mul_ne_zero (sub_ne_zero.mpr ne) pos.ne'
    rw [eq, z, Int.cast_zero] at h
    exact h rfl
  have whole : (1:ℤ) ≤ |x.num-y.num| := abs_pos.mpr kn
  have lower : (1:ℚ) ≤ |((x.num-y.num:ℤ):ℚ)| := by exact_mod_cast whole
  rw [← eq, abs_mul, abs_of_pos pos] at lower
  exact (div_le_iff₀ pos).mpr lower

private theorem strict_spacing {x y : ℚ} {K : ℕ} (hK : 2 ≤ K) (hx : x.den ≤ K)
    (hy : y.den ≤ K) (ne : x ≠ y) : 1/(K:ℚ)^2 < |x-y| := by
  have px : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have py : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
  have hk : (2:ℚ) ≤ K := by exact_mod_cast hK
  by_cases eq : x.den = y.den
  · have gt : (K:ℚ) < (K:ℚ)^2 := by nlinarith
    exact ((one_div_lt_one_div_of_lt (by linarith) gt).trans_le
      (one_div_le_one_div_of_le px (by exact_mod_cast hx))).trans_le (same_den_spacing ne eq)
  · have lt : x.den * y.den < K*K := by
      rcases lt_or_gt_of_ne eq with lt | gt
      · exact (Nat.mul_lt_mul_of_pos_right (lt.trans_le hy) y.den_pos).trans_le
          (Nat.mul_le_mul_left K hy)
      · exact (Nat.mul_lt_mul_of_pos_left (gt.trans_le hx) x.den_pos).trans_le
          (Nat.mul_le_mul_right K hx)
    have strict : (x.den:ℚ)*y.den < (K:ℚ)^2 := by rw [sq]; exact_mod_cast lt
    exact (one_div_lt_one_div_of_lt (mul_pos px py) strict).trans_le
      (ReferencePrecision.spacing x y ne)

private theorem twice_radius (K : ℕ) : radius K + radius K = 1/(K:ℚ)^2 := by
  unfold radius
  ring

private theorem decode_of_unique {K : ℕ} {y x : ℚ} (h : admissible K y x)
    (unique : ∀ v, admissible K y v → v = x) : decode K y = some x := by
  cases eq : decode K y with
  | none => exact ((decode_none_iff K y).mp eq x h).elim
  | some v => rw [unique v (decode_sound eq)]

/-- Inclusive error guarantee, including the two endpoints of the reporting window. -/
theorem decode_closed {K : ℕ} {y x : ℚ} (hK : 2 ≤ K) (h : admissible K y x) :
    decode K y = some x := by
  apply decode_of_unique h
  intro v valid
  by_contra ne
  have lower := strict_spacing hK valid.2.2.1 h.2.2.1 ne
  have upper := abs_sub_le v y x
  rw [abs_sub_comm y x] at upper
  have le := upper.trans (add_le_add valid.2.2.2 h.2.2.2)
  rw [twice_radius] at le
  exact (not_lt_of_ge le) lower

/-- A strict error guarantee works for every denominator cap. -/
theorem decode_strict {K : ℕ} {y x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : x.den ≤ K)
    (near : |x-y| < radius K) : decode K y = some x := by
  apply decode_of_unique ⟨hx, hx', hd, near.le⟩
  intro v valid
  by_contra ne
  have pv : (0:ℚ) < v.den := by exact_mod_cast v.den_pos
  have px : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have bound : (v.den:ℚ)*x.den ≤ (K:ℚ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul valid.2.2.1 hd
  have lower := (one_div_le_one_div_of_le (mul_pos pv px) bound).trans
    (ReferencePrecision.spacing v x ne)
  have upper := abs_sub_le v y x
  rw [abs_sub_comm y x] at upper
  have lt := upper.trans_lt (add_lt_add_of_le_of_lt valid.2.2.2 near)
  rw [twice_radius] at lt
  exact (not_lt_of_ge lower) lt

/-- An arbitrary signed dyadic record, supplied as integer ticks on a binary grid. -/
def dyadic (ticks : ℤ) (b : ℕ) : ℚ := Rat.divInt ticks ((2^b : ℕ):ℤ)

theorem dyadic_choice_count (K : ℕ) (ticks : ℤ) (b : ℕ) :
    (choices K (dyadic ticks b)).length ≤ 2*b+3 := by
  let y := dyadic ticks b
  have pos : 0 < (2:ℕ)^b := by positivity
  have hd : y.den ≤ 2^b := Nat.le_of_dvd pos (Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _))
  have h := (Nat.le_log2 pos.ne').2 ((Nat.log2_self_le y.den_pos.ne').trans hd)
  rw [Nat.log2_two_pow] at h
  have len := choice_count K y
  change (choices K y).length ≤ _
  omega

/-- Width sufficient even for error of an entire grid cell. -/
def gridBits (K : ℕ) : ℕ := 2*(K.log2+1) + 1

theorem cell_lt_radius {K : ℕ} (hK : 0 < K) :
    1/(2:ℚ)^(gridBits K) < radius K := by
  have square := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := K)) (by decide : 2 ≠ 0)
  have nat_lt : 2*K^2 < 2^(gridBits K) := by
    calc 2*K^2 < 2*(2^(K.log2+1))^2 := Nat.mul_lt_mul_of_pos_left square (by decide)
         _ = (2^(K.log2+1))^2 * 2 := Nat.mul_comm _ _
         _ = 2^((K.log2+1)*2) * 2 := by rw [pow_mul]
         _ = 2^(gridBits K) := by
           rw [gridBits, Nat.mul_comm 2 (K.log2+1), pow_succ (2:ℕ) ((K.log2+1)*2)]
  unfold radius
  have pos : (0:ℚ) < K := by exact_mod_cast hK
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast nat_lt

theorem decode_grid {K : ℕ} {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : x.den ≤ K)
    (ticks : ℤ) (cell : |x-dyadic ticks (gridBits K)| ≤ 1/(2:ℚ)^(gridBits K)) :
    decode K (dyadic ticks (gridBits K)) = some x :=
  decode_strict hx hx' hd (cell.trans_lt (cell_lt_radius (x.den_pos.trans_le hd)))

/-- The compiled decoder applied to a thermal reference spin. -/
theorem decode_occupancy {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (off : A → ℕ) (onE : B → ℕ) {C q : ℕ} (hq : 1 < q) (bo : ∀ a, off a ≤ C)
    (bi : ∀ a, onE a ≤ C) (y : ℚ)
    (near : |ReferenceReadout.occupancy off onE (HotReadout.fugacity q) - y| ≤
      radius ((Fintype.card A + Fintype.card B)*q^C)) :
    decode ((Fintype.card A + Fintype.card B)*q^C) y =
      some (ReferenceReadout.occupancy off onE (HotReadout.fugacity q)) := by
  have qpos : 0 < q := by omega
  have fug : 0 < HotReadout.fugacity q := by
    unfold HotReadout.fugacity
    exact div_pos (by exact_mod_cast (show 0 < q-1 by omega)) (by exact_mod_cast qpos)
  have offpos := Gibbs.partition_pos off fug
  have onpos := Gibbs.partition_pos onE fug
  have ca := Fintype.card_pos (α := A)
  have cb := Fintype.card_pos (α := B)
  apply decode_closed ((show 2 ≤ Fintype.card A + Fintype.card B by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos qpos C)))
  refine ⟨(div_pos onpos (add_pos offpos onpos)).le, ?_,
    ReferencePrecision.denominator off onE hq bo bi, near⟩
  exact (div_le_one (add_pos offpos onpos)).2 (le_add_of_nonneg_left offpos.le)

/-- At the only cap excluded from the inclusive theorem, a single reading can fit both bits. -/
theorem midpoint_ambiguity : admissible 1 (1/2) 0 ∧ admissible 1 (1/2) 1 := by
  norm_num [admissible, radius, abs_le]

#guard decode 7 (439/1024) == some (3/7)
#guard decode 3 (7/18) == some (1/3)
#guard decode 4 (-1/64) == some 0
#guard decode 2 (1/4) == none
#guard decode 1 (1/2) == some 0

end PhysicalPnp.RationalReconstruction
