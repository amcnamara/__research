import PhysicalPnp.Capacity
import PhysicalPnp.HistoryWriterReduction
import Mathlib.Combinatorics.SimpleGraph.Walk
import Mathlib.Data.Nat.Dist
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-!
# Tapes, storage and verification on hyperspheres

In the cubical mesh, `m` counts the strictly interior coordinate values on each
axis. The side has `m + 1` unit links. The round comparison uses the angular
metric. The verifier array grants an initialized polynomial-clock tape to each
certificate address and aggregates the outputs along a face of the mesh.
-/
namespace PhysicalPnp.HypersphereTape

abbrev Site (d m : ℕ) := Fin d → Fin (m + 2)
abbrev Inside {d m : ℕ} (p : Site d m) := ∀ j, 0 < (p j).val ∧ (p j).val ≤ m
abbrev Interior (d m : ℕ) := {p : Site d m // Inside p}
abbrev Surface (d m : ℕ) := {p : Site d m // ¬ Inside p}

private def interiorEquiv (d m : ℕ) : (Fin d → Fin m) ≃ Interior d m where
  toFun x := ⟨fun j => ⟨(x j).val + 1, by have h := (x j).isLt; omega⟩,
    fun j => ⟨Nat.zero_lt_succ _, (x j).isLt⟩⟩
  invFun p := fun j => ⟨(p.val j).val - 1, by have h := p.property j; omega⟩
  left_inv x := by funext j; apply Fin.ext; simp
  right_inv p := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    have h := p.property j
    change (p.val j).val - 1 + 1 = (p.val j).val
    omega

theorem interior_count (d m : ℕ) : Fintype.card (Interior d m) = m ^ d := by
  rw [← Fintype.card_congr (interiorEquiv d m)]
  simp [Fintype.card_fun]

theorem surface_count (d m : ℕ) :
    Fintype.card (Surface d m) = (m + 2) ^ d - m ^ d := by
  rw [Fintype.card_subtype_compl]
  change Fintype.card (Site d m) - Fintype.card (Interior d m) = _
  rw [interior_count]
  simp [Site, Fintype.card_fun]

/-- Exact recovery of arbitrary independent interior bits after the original
input disappears. The representation may use b bits per surface site. -/
theorem interior_storage (d m b : ℕ) :
    Capacity.Fits (id : Capacity.Word (Fintype.card (Interior d m)) → _)
      (b * Fintype.card (Surface d m)) ↔ m ^ d ≤ b * ((m + 2) ^ d - m ^ d) := by
  rw [Capacity.witness_fits_iff, interior_count, surface_count]

theorem one_bit_threshold (d m : ℕ) :
    Capacity.Fits (id : Capacity.Word (Fintype.card (Interior d m)) → _)
      (Fintype.card (Surface d m)) ↔ 2 * m ^ d ≤ (m + 2) ^ d := by
  have fit := interior_storage d m 1
  simp only [one_mul] at fit
  rw [fit]
  have h : m ^ d ≤ (m + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  omega

/-- Embed an address into the face at coordinate zero. -/
def lowFace {d m : ℕ} (u : Site d m) : Surface (d + 1) m :=
  ⟨Fin.cons 0 u, fun h => by simpa using (h 0).1⟩

/-- Each column in the volume carries the bit at its root on the face. -/
def fromFace {d m : ℕ} (word : Site d m → Bool) (p : Site (d + 1) m) : Bool :=
  word (Fin.tail p)

@[simp] theorem face_read {d m : ℕ} (word : Site d m → Bool) (u : Site d m) :
    fromFace word (lowFace u).val = word u := by simp [fromFace, lowFace]

theorem reconstruct {d m : ℕ} (word : Site d m → Bool) (p : Site (d + 1) m) :
    fromFace word p = fromFace word (lowFace (Fin.tail p)).val := by rw [face_read]; rfl

theorem face_injective (d m : ℕ) : Function.Injective (@fromFace d m) := by
  intro a b h
  funext u
  simpa using congrFun h (lowFace u).val

theorem encoded_volume_count (d m : ℕ) :
    (Finset.univ.image (@fromFace d m)).card = 2 ^ ((m + 2) ^ d) := by
  rw [Finset.card_image_of_injective _ (face_injective d m)]
  simp [Fintype.card_fun, Site]

/-- An undirected link changes exactly one coordinate by one mesh step. -/
def mesh (d m : ℕ) : SimpleGraph (Surface d m) where
  Adj p q := ∃ j, Nat.dist (p.val j).val (q.val j).val = 1 ∧
    ∀ i, i ≠ j → p.val i = q.val i
  symm := by
    rintro p q ⟨j, h, rest⟩
    exact ⟨j, (Nat.dist_comm _ _).trans h, fun i hi => (rest i hi).symm⟩
  loopless := by
    rintro p ⟨j, h, _⟩
    simp at h

theorem coordinate_bound {d m : ℕ} {p q : Surface d m}
    (walk : (mesh d m).Walk p q) (i : Fin d) :
    Nat.dist (p.val i).val (q.val i).val ≤ walk.length := by
  induction walk with
  | nil => simp
  | @cons x y z step rest ih =>
    obtain ⟨j, one, same⟩ := step
    have bound : Nat.dist (x.val i).val (y.val i).val ≤ 1 := by
      by_cases h : i = j
      · subst j; exact one.le
      · rw [same i h]; simp
    exact (Nat.dist.triangle_inequality (x.val i).val (y.val i).val (z.val i).val).trans (by
      simp only [SimpleGraph.Walk.length_cons]
      omega)

/-- The tape extends along the first axis. The second coordinate pins it to the surface. -/
def tapeSite (d m : ℕ) (i : Fin (m + 2)) : Surface (d + 2) m :=
  ⟨Fin.cons i (fun _ => 0), fun h => by simpa using (h (Fin.succ (0 : Fin (d + 1)))).1⟩

private theorem tape_step (d m : ℕ) (i j : Fin (m + 2)) (h : Nat.dist i.val j.val = 1) :
    (mesh (d + 2) m).Adj (tapeSite d m i) (tapeSite d m j) := by
  refine ⟨0, h, ?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero => exact (hk rfl).elim
  | succ k => rfl

private theorem forward (d m start steps : ℕ) (room : start + steps < m + 2) :
    ∃ walk : (mesh (d + 2) m).Walk (tapeSite d m ⟨start, by omega⟩)
      (tapeSite d m ⟨start + steps, room⟩), walk.length = steps := by
  induction steps with
  | zero => exact ⟨.nil, rfl⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have edge := tape_step d m ⟨start + t, by omega⟩ ⟨start + t.succ, room⟩ (by
      simp only [Nat.dist]; omega)
    exact ⟨w.concat edge, by simp [hw]⟩

private theorem forward_between (d m : ℕ) (i j : Fin (m + 2)) (le : i.val ≤ j.val) :
    ∃ w : (mesh (d + 2) m).Walk (tapeSite d m i) (tapeSite d m j),
      w.length = Nat.dist i.val j.val := by
  have finish : i.val + (j.val - i.val) = j.val := by omega
  obtain ⟨w, hw⟩ := forward d m i.val (j.val - i.val) (by rw [finish]; exact j.isLt)
  exact ⟨w.copy rfl (congrArg (tapeSite d m) (Fin.ext finish)), by
    simpa [Nat.dist_eq_sub_of_le le] using hw⟩

/-- Nearest-neighbor traversal of the track is optimal even among all routes on the surface. -/
theorem tape_travel (d m : ℕ) (i j : Fin (m + 2)) :
    (∀ w : (mesh (d + 2) m).Walk (tapeSite d m i) (tapeSite d m j),
      Nat.dist i.val j.val ≤ w.length) ∧
    ∃ w : (mesh (d + 2) m).Walk (tapeSite d m i) (tapeSite d m j),
      w.length = Nat.dist i.val j.val := by
  refine ⟨fun w => coordinate_bound w 0, ?_⟩
  rcases Nat.le_total i.val j.val with h | h
  · exact forward_between d m i j h
  · obtain ⟨w, hw⟩ := forward_between d m j i h
    exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse, hw, Nat.dist_comm]⟩

section Round

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Angular addresses of a tape on the great circle spanned by two unit directions. -/
noncomputable def direction (u v : E) (t : ℝ) : E :=
  Real.cos t • u + Real.sin t • v

private theorem directions_inner (u v : E) (uu : ⟪u, u⟫ = 1)
    (vv : ⟪v, v⟫ = 1) (uv : ⟪u, v⟫ = 0) (s t : ℝ) :
    ⟪direction u v s, direction u v t⟫ = Real.cos (s - t) := by
  have vu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, uv]
  simp [direction, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    uu, vv, uv, vu, Real.cos_sub]
  ring

theorem direction_norm (u v : E) (uu : ⟪u, u⟫ = 1)
    (vv : ⟪v, v⟫ = 1) (uv : ⟪u, v⟫ = 0) (t : ℝ) :
    ‖direction u v t‖ = 1 := by
  have eq := directions_inner u v uu vv uv t t
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at eq
  nlinarith [norm_nonneg (direction u v t)]

/-- On a forward arc of at most half a turn, the round metric is radius times
angular displacement, independently of the ambient dimension. -/
theorem round_tape (u v : E) (uu : ⟪u, u⟫ = 1) (vv : ⟪v, v⟫ = 1)
    (uv : ⟪u, v⟫ = 0) (R s t : ℝ) (forward : 0 ≤ t - s) (half : t - s ≤ Real.pi) :
    R * InnerProductGeometry.angle (direction u v t) (direction u v s) = R * (t - s) := by
  simp [InnerProductGeometry.angle, directions_inner u v uu vv uv, direction_norm u v uu vv uv,
    Real.arccos_cos forward half]

theorem antipodes (p : E) (R : ℝ) (positive : 0 < R) (onSphere : ‖p‖ = R) :
    R * InnerProductGeometry.angle p (-p) = R * Real.pi ∧ dist p (-p) = 2 * R := by
  have ne : p ≠ 0 := fun h => by rw [h, norm_zero] at onSphere; linarith
  constructor
  · rw [InnerProductGeometry.angle_self_neg_of_nonzero ne]
  · rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, onSphere]
    norm_num

/-- A full turn includes the case in which the shorter arc crosses angular address zero. -/
theorem round_circle_span (u v : E) (uu : ⟪u, u⟫ = 1) (vv : ⟪v, v⟫ = 1)
    (uv : ⟪u, v⟫ = 0) (R s t : ℝ) (forward : 0 ≤ t - s) (turn : t - s ≤ 2 * Real.pi) :
    R * InnerProductGeometry.angle (direction u v t) (direction u v s) =
      R * min (t - s) (2 * Real.pi - (t - s)) := by
  by_cases half : t - s ≤ Real.pi
  · rw [min_eq_left (by linarith)]
    exact round_tape u v uu vv uv R s t forward half
  · have small : 2 * Real.pi - (t - s) ≤ Real.pi := by linarith
    have nonneg : 0 ≤ 2 * Real.pi - (t - s) := by linarith
    have cosEq : Real.cos (t - s) = Real.cos (2 * Real.pi - (t - s)) := by
      simp [Real.cos_sub]
    rw [min_eq_right (by linarith)]
    simp only [InnerProductGeometry.angle, directions_inner u v uu vv uv,
      direction_norm u v uu vv uv, mul_one, div_one]
    rw [cosEq, Real.arccos_cos nonneg small]

noncomputable def cellAngle {N : ℕ} (i : Fin N) : ℝ := (2 * Real.pi / N) * i.val

def ringGap {N : ℕ} (i j : Fin N) : ℕ :=
  min (Nat.dist i.val j.val) (N - Nat.dist i.val j.val)

private theorem ring_ordered (u v : E) (uu : ⟪u, u⟫ = 1) (vv : ⟪v, v⟫ = 1)
    (uv : ⟪u, v⟫ = 0) (R : ℝ) {N : ℕ} (i j : Fin N) (order : i.val ≤ j.val) :
    R * InnerProductGeometry.angle (direction u v (cellAngle j)) (direction u v (cellAngle i)) =
      R * ((2 * Real.pi / N) * ringGap i j) := by
  let step := 2 * Real.pi / (N : ℝ)
  let h := j.val - i.val
  have posN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have full : step * N = 2 * Real.pi := div_mul_cancel₀ _ posN.ne'
  have ps : 0 ≤ step := by dsimp [step]; positivity
  have within : h ≤ N := by dsimp [h]; have := j.isLt; omega
  have forward : cellAngle j - cellAngle i = step * h := by
    simp only [cellAngle, step, h, Nat.cast_sub order, mul_sub]
  have back : 2 * Real.pi - (cellAngle j - cellAngle i) = step * (↑(N - h) : ℝ) := by
    rw [forward, Nat.cast_sub within, mul_sub, full]
  have nonneg : 0 ≤ cellAngle j - cellAngle i := by rw [forward]; positivity
  have turn : cellAngle j - cellAngle i ≤ 2 * Real.pi := by
    have hpos : 0 ≤ 2 * Real.pi - (cellAngle j - cellAngle i) := by rw [back]; positivity
    linarith
  rw [round_circle_span u v uu vv uv R _ _ nonneg turn, back, forward]
  simp only [ringGap, Nat.dist_eq_sub_of_le order, Nat.cast_min]
  exact congrArg (R * ·) (mul_min_of_nonneg _ _ ps).symm

/-- The angular distance between any two equally spaced cells, including tape wraparound. -/
theorem ring_cells (u v : E) (uu : ⟪u, u⟫ = 1) (vv : ⟪v, v⟫ = 1)
    (uv : ⟪u, v⟫ = 0) (R : ℝ) {N : ℕ} (i j : Fin N) :
    R * InnerProductGeometry.angle (direction u v (cellAngle j)) (direction u v (cellAngle i)) =
      R * ((2 * Real.pi / N) * ringGap i j) := by
  rcases Nat.le_total i.val j.val with le | le
  · exact ring_ordered u v uu vv uv R i j le
  · have eq : ringGap i j = ringGap j i := by simp only [ringGap, Nat.dist_comm i.val j.val]
    rw [InnerProductGeometry.angle_comm, eq]
    exact ring_ordered u v uu vv uv R j i le

end Round

/-- A unit subcube on a fixed face provides one distinct surface site per binary certificate. -/
def corner (m : ℕ) {k : ℕ} (bits : Fin k → Bool) : Surface (k + 1) m :=
  lowFace (fun i => if bits i then 1 else 0)

theorem corner_injective (k m : ℕ) : Function.Injective (@corner m k) := by
  intro a b same
  funext i
  have atBit := congrArg (fun p : Surface (k + 1) m => (p.val i.succ).val) same
  change (if a i then (1 : Fin (m + 2)) else 0).val =
    (if b i then (1 : Fin (m + 2)) else 0).val at atBit
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at atBit ⊢

theorem corner_count (k m : ℕ) :
    (Finset.univ.image (@corner m k)).card = 2 ^ k := by
  rw [Finset.card_image_of_injective _ (corner_injective k m)]
  simp [Fintype.card_fun]

theorem corner_hop {k m : ℕ} (a b : Fin k → Bool) (i : Fin k) (changes : a i ≠ b i)
    (fixed : ∀ j, j ≠ i → a j = b j) :
    (mesh (k + 1) m).Adj (corner m a) (corner m b) := by
  refine ⟨i.succ, ?_, ?_⟩
  · cases ha : a i <;> cases hb : b i <;> simp_all [corner, lowFace, Nat.dist]
  · intro j ne
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have eq := fixed j (fun h => ne (congrArg Fin.succ h))
      simp [corner, lowFace, eq]

/-- One round combines neighbors that differ in one publicly specified bit.
After the round the live answers occupy the zero face of that subcube. -/
def reduceCorners : (k : ℕ) → ((Fin k → Bool) → Bool) → Bool
  | 0, test => test Fin.elim0
  | k + 1, test => reduceCorners k (fun tail => test (Fin.cons false tail) || test (Fin.cons true tail))

theorem reduce_correct (k : ℕ) (test : (Fin k → Bool) → Bool) :
    reduceCorners k test = true ↔ ∃ bits, test bits = true := by
  induction k with
  | zero =>
    refine ⟨fun h => ⟨Fin.elim0, h⟩, ?_⟩
    rintro ⟨bits, yes⟩
    have h : bits = Fin.elim0 := Subsingleton.elim _ _
    simpa [reduceCorners, h] using yes
  | succ k ih =>
    rw [reduceCorners, ih]
    constructor
    · rintro ⟨tail, yes⟩
      rcases Bool.or_eq_true_iff.mp yes with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    · rintro ⟨bits, yes⟩
      refine ⟨Fin.tail bits, ?_⟩
      have h : test (Fin.cons (bits 0) (Fin.tail bits)) = true := by simpa using yes
      cases first : bits 0
      · exact Bool.or_eq_true_iff.mpr (Or.inl (first ▸ h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (first ▸ h))

/-- Count every pair in every scheduled layer, including pairs whose answer is already true. -/
def combines : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k + combines k

theorem combine_work (k : ℕ) : combines k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [combines, pow_succ]
    omega

/-- At the same side length, the independent-interior experiment crosses the
one-bit-per-boundary-site threshold between ambient dimensions two and three. -/
theorem side_eight :
    (Fintype.card (Surface 2 7) = 32 ∧ Fintype.card (Interior 2 7) = 49) ∧
    (Fintype.card (Surface 3 7) = 386 ∧ Fintype.card (Interior 3 7) = 343) ∧
    (Fintype.card (Surface 4 7) = 4160 ∧ Fintype.card (Interior 4 7) = 2401) := by
  simp only [surface_count, interior_count]
  decide

private theorem word_at_length (w : Word) (n : ℕ) (h : w.length = n) :
    ∃ a : Fin n → Bool, List.ofFn a = w := by
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

/-- The first true address bit marks the start of the certificate. The remaining
suffix is ordinary data. An address with no marker denotes the empty word. -/
def cornerWord : (k : ℕ) → (Fin (k + 1) → Bool) → Word
  | 0, _ => []
  | k + 1, bits => if bits 0 then List.ofFn (Fin.tail bits) else cornerWord k (Fin.tail bits)

theorem corner_word_bound (k : ℕ) (a : Fin (k + 1) → Bool) : (cornerWord k a).length ≤ k := by
  induction k with
  | zero => simp [cornerWord]
  | succ k ih =>
    cases h : a 0 with
    | false => simpa [cornerWord, h] using (ih (Fin.tail a)).trans (Nat.le_succ k)
    | true => simp [cornerWord, h]

theorem every_short_word (k : ℕ) (w : Word) (bound : w.length ≤ k) :
    ∃ a, cornerWord k a = w := by
  induction k with
  | zero =>
    have empty : w = [] := by simpa using bound
    exact ⟨fun _ => false, empty.symm⟩
  | succ k ih =>
    by_cases full : w.length = k + 1
    · obtain ⟨data, hd⟩ := word_at_length w _ full
      exact ⟨Fin.cons true data, by simpa [cornerWord] using hd⟩
    · obtain ⟨data, hd⟩ := ih (by omega)
      exact ⟨Fin.cons false data, by simpa [cornerWord] using hd⟩

/-- Every corner runs the same clocked tape verifier on the input and its decoded address. -/
def verifierArray (V : Machine) (x : Word) (k ticks : ℕ) : Bool :=
  reduceCorners (k + 1) fun a =>
    decide ((V.run (V.initial x (cornerWord k a)) ticks).control = .halt true)

theorem verifier_array_correct (V : Machine) (x : Word) (k ticks : ℕ) :
    verifierArray V x k ticks = true ↔ ∃ w : Word, w.length ≤ k ∧
      (V.run (V.initial x w) ticks).control = .halt true := by
  simp only [verifierArray, reduce_correct, decide_eq_true_eq]
  constructor
  · rintro ⟨a, yes⟩
    exact ⟨_, corner_word_bound k a, yes⟩
  · rintro ⟨w, hw, yes⟩
    obtain ⟨a, ha⟩ := every_short_word k w hw
    exact ⟨a, by simpa [ha] using yes⟩

/-- The ideal device supplies an initialized tape at each corner, runs a fixed
polynomial-clock machine at every site and combines the flags with an OR tree.
The OR tree provides all communication between these processors. -/
def InVerifierArray (L : Language) : Prop :=
  ∃ (V : Machine) (s p : Polynomial ℕ),
    (∀ (x : Word) (a : Fin (s.eval x.length + 1) → Bool), ∃ b,
      (V.run (V.initial x (cornerWord _ a)) (p.eval x.length)).control = .halt b) ∧
    ∀ x, verifierArray V x (s.eval x.length) (p.eval x.length) = L x

theorem array_iff_np (L : Language) : InVerifierArray L ↔ InNP L := by
  constructor
  · rintro ⟨V, s, p, stops, correct⟩
    refine ⟨V, s, p, ?_, ?_⟩
    · intro x w hw
      obtain ⟨a, ha⟩ := every_short_word _ w hw
      simpa [ha] using stops x a
    · intro x
      rw [← correct x]
      exact verifier_array_correct ..
  · rintro ⟨V, s, p, stops, correct⟩
    refine ⟨V, s, p, fun x a => stops x _ (corner_word_bound _ a), ?_⟩
    intro x
    exact Bool.eq_iff_iff.mpr ((verifier_array_correct ..).trans (correct x).symm)

theorem sequential_iff : (∀ L, InVerifierArray L → InP L) ↔ PEqualsNP := by
  constructor
  · intro sequential L
    exact ⟨p_subset_np, fun h => sequential L ((array_iff_np L).mpr h)⟩
  · intro equality L array
    exact (equality L).mpr ((array_iff_np L).mp array)

/-- One verifier mask per corner. The parallel
interpretation also assumes resources to load and evaluate each copy. -/
def rawSurfaceSAT (x : Word) : Bool :=
  reduceCorners x.length (fun bits => BinarySATVerifier.accepts x (List.ofFn bits))

theorem raw_verdict (x : Word) : rawSurfaceSAT x = HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [rawSurfaceSAT, reduce_correct, BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨bits, accepted⟩
    exact ⟨_, (BinarySATMembership.accepts_iff _ _).mp accepted⟩
  · rintro ⟨w, len, valid, consistent⟩
    obtain ⟨bits, eq⟩ := word_at_length w _ len
    exact ⟨bits, by rw [eq]; exact (BinarySATMembership.accepts_iff _ _).mpr ⟨len, valid, consistent⟩⟩

theorem native_iff : InP rawSurfaceSAT ↔ PEqualsNP := by
  rw [show rawSurfaceSAT = HistoryCNF.binarySATLanguage from funext raw_verdict]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.HypersphereTape
