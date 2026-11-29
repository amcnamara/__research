import StarTreeRankDeficit

/-! A concrete rank function for lists of finite binary comparison vectors, encoded as bit masks. -/
namespace StarTree.Binary

def sums : List Nat → List Nat
  | [] => [0]
  | v :: vs => sums vs ++ (sums vs).map (v ^^^ ·)

private theorem cancel (v x : Nat) : v ^^^ (v ^^^ x) = x := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem move (v x y : Nat) : v ^^^ (x ^^^ y) = x ^^^ (v ^^^ y) := by
  rw [← Nat.xor_assoc v x y, Nat.xor_comm v x, Nat.xor_assoc]

private theorem pair_cancel (v x y : Nat) : (v ^^^ x) ^^^ (v ^^^ y) = x ^^^ y := by
  rw [Nat.xor_assoc, move v x (v ^^^ y), cancel]

theorem sum_cons {x v : Nat} {vs : List Nat} :
    x ∈ sums (v :: vs) ↔ x ∈ sums vs ∨ v ^^^ x ∈ sums vs := by
  simp only [sums, List.mem_append, List.mem_map]
  constructor
  · rintro (hx | ⟨y, hy, h⟩)
    · exact Or.inl hx
    · subst x
      exact Or.inr ((cancel v y).symm ▸ hy)
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨_, hx, cancel v x⟩

private theorem zero_sum (vs : List Nat) : 0 ∈ sums vs := by
  induction vs with
  | nil => simp [sums]
  | cons v vs ih => exact sum_cons.mpr (Or.inl ih)

theorem sum_closed {vs : List Nat} {x y : Nat} (hx : x ∈ sums vs) (hy : y ∈ sums vs) :
    x ^^^ y ∈ sums vs := by
  induction vs generalizing x y with
  | nil =>
    simp only [sums, List.mem_singleton] at hx hy ⊢
    simp [hx, hy]
  | cons v vs ih =>
    apply sum_cons.mpr
    rcases sum_cons.mp hx with hx | hx <;> rcases sum_cons.mp hy with hy | hy
    · exact Or.inl (ih hx hy)
    · exact Or.inr (by rw [move]; exact ih hx hy)
    · exact Or.inr (by rw [← Nat.xor_assoc]; exact ih hx hy)
    · exact Or.inl (pair_cancel v x y ▸ ih hx hy)

private theorem generator {v : Nat} {vs : List Nat} (h : v ∈ vs) : v ∈ sums vs := by
  induction vs with
  | nil => contradiction
  | cons w vs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst v
      exact sum_cons.mpr (Or.inr (by simpa using zero_sum vs))
    · exact sum_cons.mpr (Or.inl (ih ht))

theorem sums_mono {u v : List Nat} (inc : u ⊆ v) : sums u ⊆ sums v := by
  induction u with
  | nil =>
    intro x hx
    have : x = 0 := by simpa [sums] using hx
    subst x
    exact zero_sum v
  | cons a us ih =>
    have tail := ih (fun x hx => inc (by simp [hx]))
    intro x hx
    rcases sum_cons.mp hx with h | h
    · exact tail h
    · have ha := generator (inc (List.mem_cons_self))
      exact cancel a x ▸ sum_closed ha (tail h)

def rank : List Nat → Nat
  | [] => 0
  | v :: vs => rank vs + if v ∈ sums vs then 0 else 1

private theorem swap_rank (a b : Nat) (vs : List Nat) :
    rank (a :: b :: vs) = rank (b :: a :: vs) := by
  have excluded {x y : Nat} (hx : x ∈ sums vs) (hy : y ∉ sums vs) : x ^^^ y ∉ sums vs := by
    intro h
    exact hy (cancel x y ▸ sum_closed hx h)
  simp only [rank, sum_cons, Nat.xor_comm b a]
  by_cases ha : a ∈ sums vs <;> by_cases hb : b ∈ sums vs
  · simp [ha, hb]
  · simp [ha, hb, excluded ha hb]
  · have hn : a ^^^ b ∉ sums vs := by simpa [Nat.xor_comm b a] using excluded hb ha
    simp [ha, hb, hn]
  · simp [ha, hb]

theorem perm_rank {u v : List Nat} (p : u.Perm v) : rank u = rank v := by
  induction p with
  | nil => rfl
  | @cons a l₁ l₂ p ih =>
    have h : a ∈ sums l₁ ↔ a ∈ sums l₂ :=
      ⟨fun h => sums_mono p.subset h, fun h => sums_mono p.symm.subset h⟩
    simp only [rank, ih, h]
  | swap a b vs => exact swap_rank b a vs
  | trans _ _ ih jh => exact ih.trans jh

private theorem repeat_rank (u v : List Nat) (h : ∀ x ∈ u, x ∈ sums v) :
    rank (u ++ v) = rank v := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    have ha := sums_mono (List.subset_append_right us v) (h a (by simp))
    simp only [List.cons_append, rank, if_pos ha, Nat.add_zero]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem append_ge (u v : List Nat) : rank v ≤ rank (u ++ v) := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a us ih => simp only [List.cons_append, rank]; omega

theorem rank_span_mono {u v : List Nat} (h : ∀ x ∈ u, x ∈ sums v) : rank u ≤ rank v := by
  calc
    rank u ≤ rank (v ++ u) := append_ge v u
    _ = rank (u ++ v) := perm_rank List.perm_append_comm
    _ = rank v := repeat_rank u v h

private theorem left_diminishing {u v : List Nat} (h : u ⊆ v) (z : List Nat) :
    rank (z ++ v) + rank u ≤ rank (z ++ u) + rank v := by
  induction z with
  | nil => simp [Nat.add_comm]
  | cons a zs ih =>
    have sup : zs ++ u ⊆ zs ++ v := by
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp id (fun q => h q))
    have step : a ∈ sums (zs ++ u) → a ∈ sums (zs ++ v) := fun h => sums_mono sup h
    simp only [List.cons_append, rank]
    by_cases hu : a ∈ sums (zs ++ u)
    · simp [hu, step hu]
      exact ih
    · by_cases hv : a ∈ sums (zs ++ v) <;> simp [hu, hv] <;> omega

theorem diminishing {u v : List Nat} (h : u ⊆ v) (z : List Nat) :
    rank (v ++ z) + rank u ≤ rank (u ++ z) + rank v := by
  rw [perm_rank (List.perm_append_comm (l₁ := v) (l₂ := z)),
      perm_rank (List.perm_append_comm (l₁ := u) (l₂ := z))]
  exact left_diminishing h z

private theorem flat_subset {α : Type} (forms : α → List Nat) {u v : List α} (h : u ⊆ v) :
    u.flatMap forms ⊆ v.flatMap forms := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨i, h hi, hx⟩

/-- A star can supply all nineteen of its actual comparison masks, with shared columns. -/
def starRank {α : Type} (forms : α → List Nat) : Rank α where
  val xs := rank (xs.flatMap forms)
  zero := rfl
  mono h := rank_span_mono (fun _ hx => generator (flat_subset forms h hx))
  diminishing h z := by
    simp only [List.flatMap_append]
    exact diminishing (flat_subset forms h) (z.flatMap forms)

private def units : Nat → List Nat
  | 0 => []
  | n+1 => 2^n :: units n

private theorem units_span (n : Nat) {x : Nat} (hx : x < 2^n) : x ∈ sums (units n) := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    exact zero_sum _
  | succ n ih =>
    apply sum_cons.mpr
    by_cases low : x < 2^n
    · exact Or.inl (ih low)
    · have one : x / 2^n = 1 := Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_lt low)
          (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
      have cleared : (2^n ^^^ x) / 2^n = 0 := by
        rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos _), one, Nat.xor_self]
      have short : (2^n ^^^ x) < 2^n := by
        have lt := (Nat.div_lt_iff_lt_mul (k := 2^n) (y := 1) (Nat.two_pow_pos _)).mp
          (show (2^n ^^^ x) / 2^n < 1 by omega)
        simpa using lt
      exact Or.inr (ih short)

private theorem units_rank_le (n : Nat) : rank (units n) ≤ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [units, rank]; split <;> omega

theorem rank_le_columns (vs : List Nat) (N : Nat) (width : ∀ v ∈ vs, v < 2^N) : rank vs ≤ N :=
  Nat.le_trans (rank_span_mono (fun v hv => units_span N (width v hv))) (units_rank_le N)

/-- For actual N-column binary masks, the local rank premise is the only supplied
rank fact. The global rank bound follows from the named coordinate basis. -/
theorem signed_star_tree_width {α : Type} (forms : α → List Nat) (t : Tree α)
    {a b d N W : Nat} (ha : 0 < a) (hb : 0 < b) (groupSize : 2*(a-1) ≤ b)
    (distinct : t.leaves.Nodup) (columns : ∀ i ∈ t.leaves, ∀ v ∈ forms i, v < 2^N)
    (localRank : ∀ xs : List α, xs.Nodup → xs ⊆ t.leaves → xs.length ≤ b →
      rank (xs.flatMap forms) = d*xs.length)
    (capacity : ∀ e ∈ (gather a t []).cuts, edgeWidth (starRank forms) e ≤ W) :
    a * (d*t.leaves.length - N) ≤ t.leaves.length*W := by
  apply tree_width (starRank forms) t ha hb groupSize distinct localRank _ capacity
  apply rank_le_columns
  intro v hv
  obtain ⟨i, hi, hv⟩ := List.mem_flatMap.mp hv
  exact columns i hi v hv

end StarTree.Binary
