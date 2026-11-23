import PhysicalPnp.SignedCutCoarea

/-! A clipped scalar difference is half the length of the symmetric
difference of two equal-length intervals. A finite sweep on their endpoints
therefore decomposes the whole signed response into Boolean cut weights.
The interval-indicator embedding also appears in Theorem 6 of Eitan
Bachmat's [Topics in Performance Analysis](https://www.cs.bgu.ac.il/~ebachmat/book-26-11-11.pdf). -/
namespace PhysicalPnp.SignedCutClip

open SignedCut (Network polarity weight)
open SignedCutCoarea (sweep_congr sweep_zero sweep_sub sweep_scale sweep_sum sweep_mono below sweep_below)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def response [Fintype E] (G : Network V E) (x : V → Bool) (u : V → K) (s : K) :=
  ∑ e, (polarity G x e : K) * min |u (G.left e)-u (G.right e)| s

/-- Right-closed intervals agree with the endpoint convention of the finite sweep. -/
def member (a b t : K) := decide (a < t ∧ t ≤ b)

def mask (u : V → K) (s t : K) (i : V) := member (u i) (u i+s) t

private def flag (b : Bool) : K := if b then 1 else 0
private def strip (a b t : K) : K := flag (member a b t)

def levels [Fintype V] (u : V → K) (s : K) :=
  (Finset.univ.image u ∪ Finset.univ.image (fun i => u i+s)).sort (· ≤ ·)

def anchor [Fintype V] (u : V → K) := -(∑ i, |u i|) - 1

omit [IsStrictOrderedRing K] in
theorem mem_levels [Fintype V] (u : V → K) (s t : K) :
    t ∈ levels u s ↔ (∃ i, u i=t) ∨ ∃ i, u i+s=t := by simp [levels]

omit [IsStrictOrderedRing K] in
theorem level_bound [Fintype V] (u : V → K) (s : K) : (levels u s).length ≤ 2*Fintype.card V := by
  rw [levels, Finset.length_sort]
  exact (Finset.card_union_le ..).trans (by simpa [two_mul] using (Nat.add_le_add
    (Finset.card_image_le (f := u) (s := Finset.univ))
    (Finset.card_image_le (f := fun i => u i+s) (s := Finset.univ))))

private theorem ordered [Fintype V] (u : V → K) {s : K} (hs : 0 ≤ s) :
    (anchor u :: levels u s).Pairwise (· < ·) := by
  have low (i : V) : anchor u < u i := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => |u j|)
      (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
    unfold anchor
    linarith only [h, neg_le_abs (u i), zero_lt_one (α := K)]
  refine List.pairwise_cons.mpr ⟨?_, Finset.sort_sorted_lt _⟩
  intro t hit
  rcases (mem_levels u s t).mp hit with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact low i
  · linarith only [low i, hs]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sweep_add (ts : List K) (f g : K → K) (a : K) :
    SignedCutCoarea.sweep (fun t => f t+g t) a ts = SignedCutCoarea.sweep f a ts + SignedCutCoarea.sweep g a ts := by
  induction ts generalizing a with
  | nil => simp [SignedCutCoarea.sweep]
  | cons t ts ih => simp only [SignedCutCoarea.sweep, ih]; ring

private theorem strip_length {ts : List K} {start a b : K} (sorted : (start::ts).Pairwise (· < ·))
    (ha : a ∈ start::ts) (hb : b ∈ start::ts) :
    SignedCutCoarea.sweep (strip a b) start ts = max (b-a) 0 := by
  by_cases ab : a ≤ b
  · have primitive (t : K) : strip a b t = below b t - below a t := by
      by_cases ta : t ≤ a
      · simp [strip, member, flag, below, ta, ta.trans ab, not_lt.mpr ta]
      · by_cases tb : t ≤ b <;> simp [strip, member, flag, below, ta, tb, lt_of_not_ge ta]
    rw [sweep_congr ts (f := strip a b) (h := fun t => below b t - below a t) (fun t _ => primitive t) start]
    rw [sweep_sub, sweep_below sorted hb, sweep_below sorted ha, max_eq_left (sub_nonneg.mpr ab)]
    ring
  · have empty (t : K) : strip a b t = 0 := by
      have no : ¬(a < t ∧ t ≤ b) := fun h => ab (h.1.le.trans h.2)
      simp [strip, member, flag, no]
    rw [sweep_congr ts (f := strip a b) (h := fun _ => 0) (fun t _ => empty t) start]
    rw [sweep_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge ab))]

private theorem overlap {a b s : K} (ab : a ≤ b) (t : K) :
    (member a (a+s) t && member b (b+s) t) = member b (a+s) t := by
  apply Bool.eq_iff_iff.mpr
  simp only [member, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h =>
    ⟨⟨lt_of_le_of_lt ab h.1, h.2⟩, ⟨h.1, h.2.trans (add_le_add_right ab s)⟩⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem xor_flag (p q : Bool) :
    flag (p ^^ q) = (flag p : K)+flag q-2*flag (p && q) := by
  cases p <;> cases q <;> norm_num [flag]

private theorem pair_ordered {ts : List K} {start a b s : K} (sorted : (start::ts).Pairwise (· < ·))
    (ab : a ≤ b) (hs : 0 ≤ s) (a0 : a ∈ start::ts) (a1 : a+s ∈ start::ts)
    (b0 : b ∈ start::ts) (b1 : b+s ∈ start::ts) :
    SignedCutCoarea.sweep (fun t => (flag (member a (a+s) t ^^ member b (b+s) t) : K)) start ts = 2*min |a-b| s := by
  have add (t : K) : (flag (member a (a+s) t ^^ member b (b+s) t) : K) =
      strip a (a+s) t + strip b (b+s) t - 2*strip b (a+s) t := by
    rw [xor_flag, overlap ab]
    rfl
  simp_rw [add]
  rw [sweep_sub, sweep_add, sweep_scale, strip_length sorted a0 a1, strip_length sorted b0 b1,
    strip_length sorted b0 a1, add_sub_cancel_left, add_sub_cancel_left, max_eq_left hs,
    abs_of_nonpos (sub_nonpos.mpr ab)]
  rcases le_total (a+s) b with apart|touch
  · rw [max_eq_right (sub_nonpos.mpr apart), min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr touch), min_eq_left (by linarith)]
    ring

theorem pair_length [Fintype V] (u : V → K) {s : K} (hs : 0 ≤ s) (i j : V) :
    SignedCutCoarea.sweep (fun t => if mask u s t i ^^ mask u s t j then (1 : K) else 0) (anchor u) (levels u s) =
      2*min |u i-u j| s := by
  have lo (v : V) : u v ∈ anchor u :: levels u s :=
    List.mem_cons_of_mem _ ((mem_levels ..).mpr (Or.inl ⟨v, rfl⟩))
  have hi (v : V) : u v+s ∈ anchor u :: levels u s :=
    List.mem_cons_of_mem _ ((mem_levels ..).mpr (Or.inr ⟨v, rfl⟩))
  rcases le_total (u i) (u j) with ab|ba
  · exact pair_ordered (ordered u hs) ab hs (lo i) (hi i) (lo j) (hi j)
  · simp_rw [Bool.xor_comm (mask u s _ i), abs_sub_comm (u i) (u j)]
    exact pair_ordered (ordered u hs) ba hs (lo j) (hi j) (lo i) (hi i)

theorem coarea [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u : V → K) {s : K} (hs : 0 ≤ s) :
    SignedCutCoarea.sweep (fun t => (weight G x (mask u s t) : K)) (anchor u) (levels u s) = 2*response G x u s := by
  have expand (t : K) : (weight G x (mask u s t) : K) =
      ∑ e, (polarity G x e : K)*(if mask u s t (G.left e) ^^ mask u s t (G.right e) then 1 else 0) := by
    simp only [weight, SignedCut.crosses, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all
  simp only [expand, sweep_sum, sweep_scale, pair_length u hs, response, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- A negative total response produces an actual negative Boolean cut at one
of the listed endpoints. No restriction on the span or signs of the field. -/
theorem negative_window [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u : V → K)
    {s : K} (hs : 0 ≤ s) (low : response G x u s < 0) :
    ∃ t ∈ levels u s, weight G x (mask u s t) < 0 := by
  by_contra! no
  have h := sweep_mono (ordered u hs) (f := fun _ => (0 : K)) (h := fun t => (weight G x (mask u s t) : K))
    (fun t ht => by change 0 ≤ (weight G x (mask u s t) : K); exact_mod_cast no t ht)
  rw [sweep_zero, coarea G x u hs] at h
  linarith

theorem nonnegative [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool)
    (stable : ∀ S, 0 ≤ weight G x S) (u : V → K) {s : K} (hs : 0 ≤ s) : 0 ≤ response G x u s := by
  by_contra! low
  obtain ⟨t, _, h⟩ := negative_window G x u hs low
  exact (not_lt_of_ge (stable _)) h

def twoLevel (A : K) (S : V → Bool) (i : V) := if S i then A else 0

theorem binary [Fintype E] (G : Network V E) (x S : V → Bool) {s A : K} (hs : 0 ≤ s) (span : s ≤ A) :
    response G x (twoLevel A S) s = s*(weight G x S : K) := by
  have ha := hs.trans span
  simp only [response, weight, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;>
    simp [twoLevel, SignedCut.crosses, a, b, abs_of_nonneg ha, min_eq_left hs, min_eq_right span, mul_comm]

theorem stable_iff [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) {s : K} (hs : 0 < s) :
    (∀ S, 0 ≤ weight G x S) ↔ ∀ u : V → K, 0 ≤ response G x u s := by
  refine ⟨fun h u => nonnegative G x h u hs.le, ?_⟩
  intro h S
  have test := h (twoLevel s S)
  rw [binary G x S hs.le le_rfl] at test
  exact_mod_cast (nonneg_of_mul_nonneg_right test hs : 0 ≤ (weight G x S : K))

theorem minimum_iff [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) {s : K} (hs : 0 < s) :
    (∀ y, SignedCut.energy G x ≤ SignedCut.energy G y) ↔ ∀ u : V → K, 0 ≤ response G x u s :=
  (SignedCut.optimal_iff G x).symm.trans (stable_iff G x hs)

theorem zero_cap [Fintype E] (G : Network V E) (x : V → Bool) (u : V → K) : response G x u 0 = 0 := by
  have drop (z : K) : min |z| 0 = 0 := min_eq_right (abs_nonneg z)
  simp [response, drop]

def mixture (L : List (K × K)) (t : K) := (L.map (fun p => p.2 * min t p.1)).sum

omit [IsStrictOrderedRing K] in
theorem mixture_expand [Fintype E] (G : Network V E) (x : V → Bool) (L : List (K × K)) (u : V → K) :
    (∑ e, (polarity G x e : K) * mixture L |u (G.left e)-u (G.right e)|) =
      (L.map (fun p => p.2 * response G x u p.1)).sum := by
  induction L with
  | nil => simp [mixture]
  | cons p L ih =>
    simp only [mixture, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib] at *
    rw [ih, response, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro _ _
    ring

theorem mixture_nonnegative [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (L : List (K × K))
    (good : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2) (stable : ∀ S, 0 ≤ weight G x S) (u : V → K) :
    0 ≤ ∑ e, (polarity G x e : K) * mixture L |u (G.left e)-u (G.right e)| := by
  rw [mixture_expand]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (good p hp).2 (nonnegative G x stable u (good p hp).1)

omit [IsStrictOrderedRing K] in
private theorem mixture_zero (L : List (K × K)) (caps : ∀ p ∈ L, 0 ≤ p.1) : mixture L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have zero := ih (fun q h => caps q (List.mem_cons_of_mem _ h))
    have cap := caps p List.mem_cons_self
    simpa [mixture, min_eq_left cap] using zero

theorem mixture_binary [Fintype E] (G : Network V E) (x S : V → Bool) (L : List (K × K))
    (caps : ∀ p ∈ L, 0 ≤ p.1) {A : K} (ha : 0 ≤ A) :
    (∑ e, (polarity G x e : K)*mixture L |twoLevel A S (G.left e)-twoLevel A S (G.right e)|) =
      mixture L A * (weight G x S : K) := by
  simp only [weight, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;>
    simp [twoLevel, SignedCut.crosses, a, b, abs_of_nonneg ha, mixture_zero L caps, mul_comm]

theorem mixture_stable_iff [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (L : List (K × K))
    (good : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2) {A : K} (ha : 0 ≤ A) (active : 0 < mixture L A) :
    (∀ S, 0 ≤ weight G x S) ↔
    ∀ u : V → K, 0 ≤ ∑ e, (polarity G x e : K)*mixture L |u (G.left e)-u (G.right e)| := by
  refine ⟨fun stable => mixture_nonnegative G x L good stable, ?_⟩
  intro h S
  have test := h (twoLevel A S)
  rw [mixture_binary G x S L (fun p hp => (good p hp).1) ha] at test
  exact_mod_cast (nonneg_of_mul_nonneg_right test active : 0 ≤ (weight G x S : K))

/-- A simultaneous uniform error in the field and in the saturation level
affects each bond by at most the larger of the two error budgets. -/
theorem precision [Fintype E] (G : Network V E) (x : V → Bool) (u v : V → K) {s t ε δ : K}
    (noise : ∀ i, |v i-u i| ≤ ε) (capNoise : |t-s| ≤ δ) :
    |response G x v t - response G x u s| ≤ (Fintype.card E : K)*max (2*ε) δ := by
  have bound (e : E) :
      |(polarity G x e : K)*(min |v (G.left e)-v (G.right e)| t - min |u (G.left e)-u (G.right e)| s)| ≤
      max (2*ε) δ := by
    have sign : |(polarity G x e : K)|=1 := by unfold polarity; split <;> norm_num
    rw [abs_mul, sign, one_mul]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    apply max_le_max _ capNoise
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [show v (G.left e)-v (G.right e)-(u (G.left e)-u (G.right e)) =
      (v (G.left e)-u (G.left e))-(v (G.right e)-u (G.right e)) by ring]
    exact (abs_sub _ _).trans ((add_le_add (noise _) (noise _)).trans_eq (two_mul ε).symm)
  rw [response, response, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun e _ => bound e)

def scan [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u : V → ℚ) (s : ℚ) :=
  (levels u s).find? (fun t => decide (weight G x (mask u s t) < 0))

theorem scan_sound [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u : V → ℚ) {s t}
    (hit : scan G x u s = some t) : weight G x (mask u s t) < 0 :=
  of_decide_eq_true (List.find?_some (p := fun t => decide (weight G x (mask u s t) < 0)) hit)

theorem scan_complete [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u : V → ℚ) {s}
    (hs : 0 ≤ s) (low : response G x u s < 0) : ∃ t, scan G x u s = some t := by
  obtain ⟨t, mem, bad⟩ := negative_window G x u hs low
  cases h : scan G x u s with
  | some v => exact ⟨v, rfl⟩
  | none =>
    have impossible := List.find?_eq_none.mp h t mem
    simp [bad] at impossible

theorem robust_scan [Fintype V] [Fintype E] (G : Network V E) (x : V → Bool) (u v : V → ℚ) {s t ε δ : ℚ}
    (ht : 0 ≤ t) (noise : ∀ i, |v i-u i| ≤ ε) (capNoise : |t-s| ≤ δ)
    (margin : response G x u s + (Fintype.card E : ℚ)*max (2*ε) δ < 0) :
    ∃ a, scan G x v t = some a ∧ weight G x (mask v t a) < 0 := by
  have hi := (abs_le.mp (precision G x u v noise capNoise)).2
  obtain ⟨a, hit⟩ := scan_complete G x v ht (by linarith)
  exact ⟨a, hit, scan_sound _ _ _ hit⟩

/-- Three well-separated levels on an unstable triangle saturate all three
bonds. A Boolean cut can cross at most two of them. -/
theorem three_levels :
    let G : Network (Fin 3) (Fin 3) := ⟨![0,1,0], ![1,2,2], fun _ => true⟩
    let x : Fin 3 → Bool := fun _ => false
    (∀ S, -2 ≤ weight G x S) ∧ (∃ S, weight G x S = -2) ∧
      response G x (![0,1,2] : Fin 3 → ℚ) 1 = -3 := by
  dsimp only
  exact ⟨by decide +kernel, ⟨![false,true,false], by decide +kernel⟩, by decide +kernel⟩

end PhysicalPnp.SignedCutClip
