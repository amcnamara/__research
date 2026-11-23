import PhysicalPnp.PhaseLeafCount
import PhysicalPnp.Transmission
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

/-! Adaptive deterministic parity queries on an unknown witness relation. -/

namespace PhysicalPnp.ParityQueries

open scoped symmDiff

variable {A : Type} [DecidableEq A]

/-- The oracle returns the parity of the number of actual witnesses in the queried mask. -/
def reply (w mask : Finset A) : Bool := decide ((w ∩ mask).card % 2 = 1)

@[simp] theorem reply_empty (mask : Finset A) : reply ∅ mask = false := by simp [reply]

theorem reply_comm (w mask : Finset A) : reply w mask = reply mask w := by simp [reply, Finset.inter_comm]

theorem reply_singleton (w : Finset A) (a : A) : reply w {a} = decide (a ∈ w) := by
  by_cases h : a ∈ w
  · simp [reply, Finset.inter_singleton_of_mem h, h]
  · simp [reply, Finset.inter_singleton_of_not_mem h, h]

/-- Subtracting two relations over F₂ is symmetric difference of their supports. -/
theorem reply_symmDiff (s t mask : Finset A) :
    reply (s ∆ t) mask = (reply s mask).xor (reply t mask) := by
  let a := s ∩ mask
  let b := t ∩ mask
  have parts : (s ∆ t) ∩ mask = (a \ b) ∪ (b \ a) := by
    ext x
    simp only [a, b, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have disjoint : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have left := Finset.card_sdiff_add_card_inter a b
  have right := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at right
  have parity : ((s ∆ t) ∩ mask).card % 2 = (a.card + b.card) % 2 := by
    rw [parts, Finset.card_union_of_disjoint disjoint]
    omega
  change decide (((s ∆ t) ∩ mask).card % 2 = 1) =
    (decide (a.card % 2 = 1)).xor (decide (b.card % 2 = 1))
  rw [parity, Nat.add_mod]
  have bit (v : ℕ) : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases bit a.card with h | h <;> rcases bit b.card with g | g <;> simp [h, g]

def signature (masks : List (Finset A)) (w : Finset A) (i : Fin masks.length) := reply w (masks.get i)

private theorem equal_signatures (masks : List (Finset A)) (s t : Finset A)
    (same : signature masks s = signature masks t) : ∀ m ∈ masks, reply (s ∆ t) m = false := by
  intro m hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  rw [reply_symmDiff, show reply s (masks.get i) = reply t (masks.get i) from congrFun same i]
  simp

/-- With fewer masks than available points, a nonempty invisible relation can be
chosen inside any supplied pool and has at most one more point than there are masks. -/
theorem sparse_kernel (masks : List (Finset A)) (pool : Finset A) (more : masks.length < pool.card) :
    ∃ w : Finset A, w ⊆ pool ∧ w.Nonempty ∧ w.card ≤ masks.length + 1 ∧
      ∀ m ∈ masks, reply w m = false := by
  obtain ⟨u, sub, hu⟩ := Finset.exists_subset_card_eq (show masks.length + 1 ≤ pool.card by omega)
  have big : (Finset.univ : Finset (Fin masks.length → Bool)).card < u.powerset.card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.card_powerset, hu,
      pow_succ]
    have h : 0 < 2 ^ masks.length := pow_pos (by decide) _
    omega
  obtain ⟨s, hs, t, ht, ne, same⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := signature masks) big (fun _ _ => Finset.mem_univ _)
  have inside : s ∆ t ⊆ u := by
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h, _⟩ | ⟨h, _⟩
    · exact Finset.mem_powerset.mp hs h
    · exact Finset.mem_powerset.mp ht h
  exact ⟨s ∆ t, inside.trans sub, Finset.symmDiff_nonempty.mpr ne, (Finset.card_le_card inside).trans_eq hu,
    equal_signatures masks s t same⟩

/-- Trees may stop after different numbers of queries on different relations. -/
abbrev Reader (A : Type) := PhaseLeafCount.Tree (Finset A) Bool

def verdict (r : Reader A) (w : Finset A) : Bool := r.eval (fun m s => reply s m) (fun b _ => b) w

def transcript (w : Finset A) : Reader A → List (Finset A × Bool)
  | .leaf _ => []
  | .node mask low high =>
    let b := reply w mask
    (mask, b) :: if b then transcript w high else transcript w low

def zeroMasks : Reader A → List (Finset A)
  | .leaf _ => []
  | .node mask low _ => mask :: zeroMasks low

theorem empty_trace (r : Reader A) :
    transcript ∅ r = (zeroMasks r).map (fun m => (m, false)) := by
  induction r <;> simp_all [transcript, zeroMasks]

private theorem follows_zero (r : Reader A) (w : Finset A)
    (invisible : ∀ m ∈ zeroMasks r, reply w m = false) :
    transcript w r = transcript ∅ r ∧ verdict r w = verdict r ∅ := by
  induction r with
  | leaf => exact ⟨rfl, rfl⟩
  | node m lo hi il _ =>
    have hm := invisible m List.mem_cons_self
    have rest := il (fun a ha => invisible a (List.mem_cons_of_mem _ ha))
    simpa [transcript, verdict, PhaseLeafCount.Tree.eval, hm] using rest

theorem sparse_transcript (r : Reader A) (pool : Finset A) (more : (transcript ∅ r).length < pool.card) :
    ∃ w : Finset A, w ⊆ pool ∧ w.Nonempty ∧ w.card ≤ (transcript ∅ r).length + 1 ∧
      transcript w r = transcript ∅ r ∧ verdict r w = verdict r ∅ := by
  have len : (transcript ∅ r).length = (zeroMasks r).length := by simp [empty_trace]
  obtain ⟨w, sub, pos, small, invisible⟩ := sparse_kernel (zeroMasks r) pool (by omega)
  exact ⟨w, sub, pos, small.trans_eq (by rw [len]), follows_zero r w invisible⟩

/-- Only the length of the empty relation's path enters the bound. -/
theorem exact_depth [Fintype A] (r : Reader A) (correct : ∀ w, verdict r w = true ↔ w.Nonempty) :
    Fintype.card A ≤ (transcript ∅ r).length := by
  by_contra! short
  obtain ⟨w, _, pos, _, _, same⟩ := sparse_transcript r Finset.univ (by simpa using short)
  have yes := (correct w).mpr pos
  exact Finset.not_nonempty_empty ((correct ∅).mp (same ▸ yes))

/-- A single nonadaptive list that works on every witness relation needs N masks as well. -/
theorem common_list_bound [Fintype A] (masks : List (Finset A))
    (hits : ∀ w : Finset A, w.Nonempty → ∃ m ∈ masks, reply w m = true) :
    Fintype.card A ≤ masks.length := by
  by_contra! short
  obtain ⟨w, _, pos, _, miss⟩ := sparse_kernel masks Finset.univ (by simpa using short)
  obtain ⟨m, hm, positive⟩ := hits w pos
  simp [miss m hm] at positive

theorem witness_depth {s} (r : Reader (Transmission.Word s))
    (correct : ∀ w, verdict r w = true ↔ w.Nonempty) : 2 ^ s ≤ (transcript ∅ r).length := by
  simpa [Transmission.Word, Fintype.card_fun] using exact_depth r correct

/-- Stop as soon as some proposed mask has odd overlap. -/
def scanMasks : List (Finset A) → Reader A
  | [] => .leaf false
  | m :: ms => .node m (scanMasks ms) (.leaf true)

theorem scanMasks_correct (masks : List (Finset A)) (w : Finset A) :
    verdict (scanMasks masks) w = true ↔ ∃ mask ∈ masks, reply w mask = true := by
  induction masks with
  | nil => simp [scanMasks, verdict, PhaseLeafCount.Tree.eval]
  | cons m ms ih =>
    cases h : reply w m <;> simp [scanMasks, verdict, PhaseLeafCount.Tree.eval, h] at ih ⊢
    exact ih

theorem scanMasks_empty_length (masks : List (Finset A)) : (transcript ∅ (scanMasks masks)).length = masks.length := by
  induction masks <;> simp_all [transcript, scanMasks]

def scan (xs : List A) : Reader A := scanMasks (xs.map fun a => {a})

theorem scan_correct (xs : List A) (w : Finset A) :
    verdict (scan xs) w = true ↔ ∃ a ∈ xs, a ∈ w := by
  simp [scan, scanMasks_correct, reply_singleton]

theorem scan_empty_length (xs : List A) : (transcript ∅ (scan xs)).length = xs.length := by
  simp [scan, scanMasks_empty_length]

theorem singleton_sharp [Fintype A] :
    ∃ r : Reader A, (∀ w, verdict r w = true ↔ w.Nonempty) ∧ (transcript ∅ r).length = Fintype.card A := by
  refine ⟨scan (Finset.univ : Finset A).toList, ?_, ?_⟩
  · intro w
    simp [scan_correct, Finset.Nonempty]
  · simp [scan_empty_length]

abbrev Word (s : ℕ) := Transmission.Word s
abbrev DNF (s : ℕ) := List (List (Transmission.Literal s))

def cube {s} (w : Word s) := List.ofFn (fun i : Fin s => (i, w i))

def evalDNF {s} (d : DNF s) (w : Word s) : Bool :=
  d.any fun c => c.all fun l => w l.1 == l.2

def pointDNF {s} (xs : List (Word s)) : DNF s := xs.map cube

theorem cube_matches {s} (u w : Word s) :
    (cube u).all (fun l => w l.1 == l.2) = true ↔ w = u := by
  simp [cube, List.all_eq_true, funext_iff]

theorem pointDNF_matches {s} (xs : List (Word s)) (w : Word s) : evalDNF (pointDNF xs) w = true ↔ w ∈ xs := by
  simp only [evalDNF, pointDNF, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, yes⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    simpa [(cube_matches u w).mp yes] using hu
  · intro hw
    exact ⟨cube w, List.mem_map.mpr ⟨w, hw, rfl⟩, (cube_matches w w).mpr rfl⟩

theorem pointDNF_size {s} (xs : List (Word s)) :
    (pointDNF xs).length = xs.length ∧ ((pointDNF xs).map List.length).sum = s * xs.length := by
  induction xs with
  | nil => simp [pointDNF]
  | cons a xs ih =>
    change ((cube a :: pointDNF xs).length = _) ∧ ((cube a :: pointDNF xs).map List.length).sum = _
    constructor
    · simp [ih.1]
    · simp only [List.map_cons, List.sum_cons, List.length_cons, cube, List.length_ofFn, ih.2, Nat.mul_succ]
      exact Nat.add_comm _ _

/-- A genuine explicit DNF of at most t+1 witness rows, each having s literals,
can produce the exact empty transcript of a deterministic t-query path. -/
theorem small_DNF_collision {s} (r : Reader (Word s)) (short : (transcript ∅ r).length < 2 ^ s) :
    ∃ (xs : List (Word s)) (w : Finset (Word s)), xs.Nodup ∧ xs.length ≤ (transcript ∅ r).length + 1 ∧
      w.Nonempty ∧ (∀ a, evalDNF (pointDNF xs) a = true ↔ a ∈ w) ∧
        transcript w r = transcript ∅ r ∧ verdict r w = verdict r ∅ := by
  have h : (transcript ∅ r).length < (Finset.univ : Finset (Word s)).card := by
    simpa [Word, Transmission.Word, Fintype.card_fun] using short
  obtain ⟨w, _, pos, small, same, hv⟩ := sparse_transcript r Finset.univ h
  exact ⟨w.toList, w, w.nodup_toList, by simpa using small, pos,
    fun a => by simp [pointDNF_matches], same, hv⟩

theorem full_mask [Fintype A] (w : Finset A) : reply w Finset.univ = decide (w.card % 2 = 1) := by
  simp [reply]

theorem isolated_full_mask [Fintype A] (u : A) : reply {u} Finset.univ = true := by simp [full_mask]

theorem one_witness_lower (u : A) (r : Reader A)
    (correct : ∀ w : Finset A, w.card ≤ 1 → (verdict r w = true ↔ w.Nonempty)) :
    1 ≤ (transcript ∅ r).length := by
  cases r with
  | leaf b =>
    have yes : verdict (.leaf b) (∅ : Finset A) = true := (correct {u} (by simp)).mpr (by simp)
    exact (Finset.not_nonempty_empty ((correct ∅ (by simp)).mp yes)).elim
  | node => simp [transcript]

theorem one_witness_upper [Fintype A] :
    (∀ w : Finset A, w.card ≤ 1 →
      (verdict (scanMasks [Finset.univ]) w = true ↔ w.Nonempty)) ∧
      (transcript (∅ : Finset A) (scanMasks [Finset.univ])).length = 1 := by
  constructor
  · intro w small
    simp [scanMasks_correct, full_mask, ← Finset.card_pos]
    omega
  · simp [scanMasks_empty_length]

private theorem reply_mask_symmDiff (w a b : Finset A) :
    reply w (a ∆ b) = (reply w a).xor (reply w b) := by
  calc
    _ = reply (a ∆ b) w := reply_comm _ _
    _ = (reply a w).xor (reply b w) := reply_symmDiff _ _ _
    _ = _ := by rw [reply_comm a w, reply_comm b w]

theorem random_mask_half [Fintype A] (w : Finset A) (nonempty : w.Nonempty) :
    2 * (Finset.univ.filter (fun m : Finset A => reply w m = false)).card = 2 ^ Fintype.card A := by
  obtain ⟨u, hu⟩ := nonempty
  let yes := Finset.univ.filter (fun m : Finset A => reply w m = true)
  let no := Finset.univ.filter (fun m : Finset A => reply w m = false)
  have flip (m : Finset A) : reply w (m ∆ {u}) = !(reply w m) := by
    simp [reply_mask_symmDiff, reply_singleton, hu]
  have restore (m : Finset A) : (m ∆ {u}) ∆ {u} = m := by simp [symmDiff_assoc]
  have equal : yes.card = no.card := by
    refine Finset.card_bij' (fun m _ => m ∆ {u}) (fun m _ => m ∆ {u}) ?_ ?_
      (fun m _ => restore m) (fun m _ => restore m)
    · intro m hm
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [flip, (Finset.mem_filter.mp hm).2]; rfl⟩
    · intro m hm
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [flip, (Finset.mem_filter.mp hm).2]; rfl⟩
  have total : yes.card + no.card = 2 ^ Fintype.card A := by
    simpa [yes, no] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Finset A))) (fun m => reply w m = true)
  change 2 * no.card = _
  omega

/-- For independent uniformly chosen masks, exactly one in 2^d mask tuples misses
every witness, for each fixed nonempty relation. -/
theorem independent_masks [Fintype A] (w : Finset A) (nonempty : w.Nonempty) (d : ℕ) :
    2 ^ d * Fintype.card (Fin d → {m : Finset A // reply w m = false}) = Fintype.card (Fin d → Finset A) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ← mul_pow, Fintype.card_subtype, Fintype.card_finset]
  rw [random_mask_half w nonempty]

/-- Equality-check masks illustrate that the t+1-point collision estimate is sharp. -/
def compareFirst (t : ℕ) : List (Finset (Fin (t + 1))) := List.ofFn fun i : Fin t => {0, i.succ}

theorem compareFirst_length (t : ℕ) : (compareFirst t).length = t := by simp [compareFirst]

theorem compareFirst_all_miss (t : ℕ) (m : Finset (Fin (t + 1))) (hm : m ∈ compareFirst t) :
    reply Finset.univ m = false := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  simp [reply, i.succ_ne_zero.symm]

theorem compareFirst_kernel (t : ℕ) (w : Finset (Fin (t + 1))) (nonempty : w.Nonempty)
    (miss : ∀ m ∈ compareFirst t, reply w m = false) : w = Finset.univ := by
  have agree (i : Fin t) : i.succ ∈ w ↔ 0 ∈ w := by
    have hi : ({0, i.succ} : Finset (Fin (t + 1))) ∈ compareFirst t := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hv := miss _ hi
    have pair : ({0, i.succ} : Finset (Fin (t + 1))) = {0} ∆ {i.succ} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
      by_cases h : j = 0
      · subst j
        simp [i.succ_ne_zero.symm]
      · simp [h]
    rw [pair, reply_mask_symmDiff, reply_singleton, reply_singleton] at hv
    by_cases a : 0 ∈ w <;> by_cases b : i.succ ∈ w <;> simp_all
  have allEq (j : Fin (t + 1)) : j ∈ w ↔ 0 ∈ w := by
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact agree i
  obtain ⟨j, hj⟩ := nonempty
  exact Finset.eq_univ_of_forall fun i => (allEq i).mpr ((allEq j).mp hj)

/-- All supports of size at most d must have distinct zero-path signatures if the reader
decides emptiness for supports of size up to 2d. -/
theorem sparse_ball_bound [Fintype A] (r : Reader A) (d : ℕ)
    (correct : ∀ w : Finset A, w.card ≤ 2 * d → (verdict r w = true ↔ w.Nonempty)) :
    Fintype.card {w : Finset A // w.card ≤ d} ≤ 2 ^ (transcript ∅ r).length := by
  let sig (w : {w : Finset A // w.card ≤ d}) := signature (zeroMasks r) w.val
  have inj : Function.Injective sig := by
    intro x y same
    apply Subtype.ext
    by_contra ne
    have sub : x.val ∆ y.val ⊆ x.val ∪ y.val := by
      intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨h, _⟩ | ⟨h, _⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have small := (Finset.card_le_card sub).trans (Finset.card_union_le x.val y.val)
    have yes := (correct _ (by have := x.property; have := y.property; omega :
      (x.val ∆ y.val).card ≤ 2 * d)).mpr (Finset.symmDiff_nonempty.mpr ne)
    have path := (follows_zero _ _ (equal_signatures _ _ _ same)).2
    exact Finset.not_nonempty_empty ((correct ∅ (by simp)).mp (path ▸ yes))
  simpa [Fintype.card_fun, empty_trace] using Fintype.card_le_of_injective _ inj

theorem sparse_binomial_bound [Fintype A] (r : Reader A) (d : ℕ)
    (correct : ∀ w : Finset A, w.card ≤ 2 * d → (verdict r w = true ↔ w.Nonempty)) :
    (Fintype.card A).choose d ≤ 2 ^ (transcript ∅ r).length := by
  let layer := (Finset.univ : Finset A).powersetCard d
  let embed (w : layer) : {s : Finset A // s.card ≤ d} := ⟨w.val, (Finset.mem_powersetCard.mp w.property).2.le⟩
  have inj : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun v : {s : Finset A // s.card ≤ d} => v.val) h)
  have hs := (Fintype.card_le_of_injective embed inj).trans (sparse_ball_bound r d correct)
  simpa [layer, Finset.card_powersetCard] using hs

theorem two_witness_lower (s : ℕ) (r : Reader (Word s))
    (correct : ∀ w : Finset (Word s), w.card ≤ 2 → (verdict r w = true ↔ w.Nonempty)) :
    s + 1 ≤ (transcript ∅ r).length := by
  let point : Option (Word s) → {w : Finset (Word s) // w.card ≤ 1}
    | none => ⟨∅, by simp⟩
    | some a => ⟨{a}, by simp⟩
  have inj : Function.Injective point := by
    rintro (_ | a) (_ | b) he <;> have h := congrArg Subtype.val he <;> simp_all [point]
    exact (Finset.singleton_ne_empty _) he.symm
  have n := (Fintype.card_le_of_injective point inj).trans (sparse_ball_bound r 1 (by simpa using correct))
  have hcard : 2 ^ s + 1 ≤ 2 ^ (transcript ∅ r).length := by
    simpa [Fintype.card_option, Word, Transmission.Word, Fintype.card_fun] using n
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro short
  have hp : 2 ^ (transcript ∅ r).length ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) short
  exact Nat.not_succ_le_self _ (hcard.trans hp)

def coordinate {s} (i : Fin s) : Finset (Word s) :=
  Finset.univ.filter fun a : Word s => a i = true

def twoMasks (s : ℕ) : List (Finset (Word s)) := Finset.univ :: List.ofFn (coordinate (s := s))

private theorem pair_diff {x y : A} (h : x ≠ y) : ({x, y} : Finset A) = {x} ∆ {y} := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
  by_cases hj : j = x
  · subst j; simp [h]
  · simp [hj]

/-- The full mask detects a single witness, and some coordinate separates every distinct pair. -/
theorem two_witness_upper (s : ℕ) :
    (∀ w : Finset (Word s), w.card ≤ 2 → (verdict (scanMasks (twoMasks s)) w = true ↔ w.Nonempty)) ∧
    (transcript ∅ (scanMasks (twoMasks s))).length = s + 1 := by
  constructor
  · intro w small
    rw [scanMasks_correct]
    constructor
    · rintro ⟨m, _, hm⟩
      by_contra empty
      have he := Finset.not_nonempty_iff_eq_empty.mp empty
      simp [he] at hm
    · intro pos
      have positive := Finset.card_pos.mpr pos
      rcases (show w.card = 1 ∨ w.card = 2 by omega) with one | two
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp one
        exact ⟨_, List.mem_cons_self, isolated_full_mask a⟩
      · obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp two
        obtain ⟨i, hi⟩ : ∃ i : Fin s, a i ≠ b i := by
          by_contra! same
          exact ne (funext same)
        refine ⟨coordinate i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
        rw [pair_diff ne, reply_symmDiff, reply_comm {a}, reply_comm {b}, reply_singleton, reply_singleton]
        cases va : a i <;> cases vb : b i <;> simp_all [coordinate]
  · simp [scanMasks_empty_length, twoMasks]

end PhysicalPnp.ParityQueries
