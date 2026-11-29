import Std.Tactic

/-! Rank deficits for the actual edge cuts made by grouping leaves of a binary tree. -/
namespace StarTree

variable {α : Type}

inductive Tree (α : Type) where
  | leaf (site : α)
  | fork (left right : Tree α)

def Tree.leaves : Tree α → List α
  | .leaf x => [x]
  | .fork l r => l.leaves ++ r.leaves

structure Cut (α : Type) where
  piece : List α
  below : List α
  outside : List α

structure Groups (α : Type) where
  loose : List α
  cuts : List (Cut α)

def Groups.all (p : Groups α) := p.loose ++ p.cuts.flatMap Cut.piece

def finishChild (a : Nat) (below outside : List α) (p : Groups α) : Groups α :=
  if a ≤ p.loose.length then ⟨[], ⟨p.loose, below, outside⟩ :: p.cuts⟩ else p

def joinGroups (l r : Groups α) : Groups α := ⟨l.loose ++ r.loose, l.cuts ++ r.cuts⟩

/-- Keep the root open. A sealed child records both shores of that original edge. -/
def gather (a : Nat) : Tree α → List α → Groups α
  | .leaf x, _ => ⟨[x], []⟩
  | .fork l r, out =>
    let ol := r.leaves ++ out
    let oright := l.leaves ++ out
    joinGroups (finishChild a l.leaves ol (gather a l ol))
      (finishChild a r.leaves oright (gather a r oright))

/-- In preorder every earlier piece lies outside the present original subtree. -/
def Ordered (past : List α) : List (Cut α) → Prop
  | [] => True
  | e :: es => e.piece ⊆ e.below ∧ past ⊆ e.outside ∧ Ordered (past ++ e.piece) es

private theorem ordered_shrink {es : List (Cut α)} {past small : List α}
    (h : Ordered past es) (hs : small ⊆ past) : Ordered small es := by
  induction es generalizing past small with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hp, ho, ht⟩ := h
    refine ⟨hp, List.Subset.trans hs ho, ih ht ?_⟩
    intro x hx
    simpa only [List.mem_append] using (List.mem_append.mp hx).imp (fun h => hs h) id

private theorem ordered_join {xs ys : List (Cut α)} {past : List α} (hl : Ordered past xs)
    (hr : Ordered (past ++ xs.flatMap Cut.piece) ys) : Ordered past (xs ++ ys) := by
  induction xs generalizing past with
  | nil => simpa using hr
  | cons e xs ih =>
    obtain ⟨hp, ho, ht⟩ := hl
    exact ⟨hp, ho, ih ht (by simpa [List.flatMap_cons, List.append_assoc] using hr)⟩

structure Valid (p : Groups α) (below outside : List α) : Prop where
  accounts : p.all.Perm below
  ordered : Ordered (outside ++ p.loose) p.cuts

private theorem seal_valid {p : Groups α} {below out : List α} (a : Nat)
    (h : Valid p below out) : Valid (finishChild a below out p) below out := by
  unfold finishChild
  split
  · refine ⟨?_, ?_⟩
    · simpa [Groups.all] using h.accounts
    · simp only [List.append_nil, Ordered]
      exact ⟨List.Subset.trans (List.subset_append_left p.loose _) (fun _ hx => h.accounts.mem_iff.mp hx),
        List.Subset.refl _, h.ordered⟩
  · exact h

private theorem join_valid {l r : Groups α} {ls rs out : List α}
    (hl : Valid l ls (rs ++ out)) (hr : Valid r rs (ls ++ out)) :
    Valid (joinGroups l r) (ls ++ rs) out := by
  constructor
  · have sw : (r.loose ++ l.cuts.flatMap Cut.piece).Perm (l.cuts.flatMap Cut.piece ++ r.loose) :=
      List.perm_append_comm
    have h := (sw.append_right (r.cuts.flatMap Cut.piece)).append_left l.loose
    have merged := hl.accounts.append hr.accounts
    simp only [Groups.all, List.append_assoc] at h merged
    simpa [joinGroups, Groups.all, List.append_assoc] using h.trans merged
  · apply ordered_join
    · apply ordered_shrink hl.ordered
      intro x hx
      simp only [joinGroups, List.mem_append] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inl (hr.accounts.mem_iff.mp (List.mem_append_left _ hx)))
    · apply ordered_shrink hr.ordered
      intro x hx
      simp only [joinGroups, List.mem_append] at hx ⊢
      rcases hx with ((hx | hx | hx) | hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl (hl.accounts.mem_iff.mp (List.mem_append_left _ hx)))
      · exact Or.inr hx
      · exact Or.inl (Or.inl (hl.accounts.mem_iff.mp (List.mem_append_right _ hx)))

theorem gather_valid (a : Nat) (t : Tree α) (out : List α) :
    Valid (gather a t out) t.leaves out := by
  induction t generalizing out with
  | leaf x => exact ⟨List.Perm.rfl, True.intro⟩
  | fork l r il ir => exact join_valid (seal_valid a (il _)) (seal_valid a (ir _))

/-- The finite rank of lists of stars, each carrying an arbitrary vector subspace.
The last field is the usual diminishing-returns form of rank submodularity. -/
structure Rank (α : Type) where
  val : List α → Nat
  zero : val [] = 0
  mono : ∀ {u v}, u ⊆ v → val u ≤ val v
  diminishing : ∀ {u v}, u ⊆ v → ∀ z, val (v ++ z) + val u ≤ val (u ++ z) + val v

def Rank.overlap (R : Rank α) (u v : List α) := R.val u + R.val v - R.val (u ++ v)

private theorem rank_equiv (R : Rank α) {u v : List α} (h : ∀ x, x ∈ u ↔ x ∈ v) :
    R.val u = R.val v :=
  Nat.le_antisymm (R.mono (fun x hx => (h x).mp hx)) (R.mono (fun x hx => (h x).mpr hx))

private theorem rank_comm (R : Rank α) (u v : List α) : R.val (u ++ v) = R.val (v ++ u) :=
  rank_equiv R (by simp [or_comm])

private theorem overlap_exact (R : Rank α) (u v : List α) :
    R.val (u ++ v) + R.overlap u v = R.val u + R.val v := by
  have h := R.diminishing (u := []) (v := u) (by simp) v
  simp only [R.zero, List.nil_append, Nat.add_zero] at h
  unfold Rank.overlap
  omega

private theorem overlap_comm (R : Rank α) (u v : List α) : R.overlap u v = R.overlap v u := by
  simp only [Rank.overlap, rank_comm R u v, Nat.add_comm (R.val u) (R.val v)]

private theorem overlap_left (R : Rank α) {p u : List α} (hp : p ⊆ u) (v : List α) :
    R.overlap p v ≤ R.overlap u v := by
  have h := R.diminishing hp v
  have h1 := overlap_exact R p v
  have h2 := overlap_exact R u v
  omega

theorem overlap_mono (R : Rank α) {p q u v : List α} (hp : p ⊆ u) (hq : q ⊆ v) :
    R.overlap p q ≤ R.overlap u v := by
  apply Nat.le_trans (overlap_left R hp q)
  rw [overlap_comm R u q, overlap_comm R u v]
  exact overlap_left R hq u

def sumCuts (f : Cut α → Nat) : List (Cut α) → Nat
  | [] => 0
  | e :: es => f e + sumCuts f es

def edgeWidth (R : Rank α) (e : Cut α) := R.overlap e.below e.outside

theorem preorder_deficit (R : Rank α) (es : List (Cut α)) (past : List α)
    (h : Ordered past es) :
    R.val past + sumCuts (fun e => R.val e.piece) es ≤
      R.val (past ++ es.flatMap Cut.piece) + sumCuts (edgeWidth R) es := by
  induction es generalizing past with
  | nil => simp [sumCuts]
  | cons e es ih =>
    obtain ⟨hp, ho, ht⟩ := h
    have step := ih (past ++ e.piece) ht
    have exactRank := overlap_exact R past e.piece
    have price := overlap_mono R hp ho
    rw [overlap_comm R e.piece past] at price
    simp only [List.flatMap_cons, List.append_assoc, sumCuts, edgeWidth] at step ⊢
    omega

/-- The uncut root is free, including when every leaf was sealed below it. -/
theorem tree_rank_deficit (R : Rank α) (a : Nat) (t : Tree α) :
    let p := gather a t []
    R.val p.loose + sumCuts (fun e => R.val e.piece) p.cuts ≤
      R.val t.leaves + sumCuts (edgeWidth R) p.cuts := by
  let p := gather a t []
  have h := gather_valid a t []
  have hpre := preorder_deficit R p.cuts p.loose (by simpa [p] using h.ordered)
  exact (rank_equiv R (fun _ => h.accounts.mem_iff)) ▸ hpre

/-- Each individual positive deficiency is paid by fresh rank, even if a different
cut has width much larger than the rank of its assigned piece. -/
theorem positive_deficits (R : Rank α) (es : List (Cut α)) (past : List α)
    (h : Ordered past es) :
    R.val past + sumCuts (fun e => R.val e.piece - edgeWidth R e) es ≤
      R.val (past ++ es.flatMap Cut.piece) := by
  induction es generalizing past with
  | nil => simp [sumCuts]
  | cons e es ih =>
    obtain ⟨hp, ho, ht⟩ := h
    have step := ih (past ++ e.piece) ht
    have exactRank := overlap_exact R past e.piece
    have mono := R.mono (List.subset_append_left past e.piece)
    have price := overlap_mono R hp ho
    rw [overlap_comm R e.piece past] at price
    simp only [List.flatMap_cons, List.append_assoc, sumCuts, edgeWidth] at step ⊢
    omega

theorem tree_positive_deficits (R : Rank α) (a : Nat) (t : Tree α) :
    let p := gather a t []
    R.val p.loose + sumCuts (fun e => R.val e.piece - edgeWidth R e) p.cuts ≤ R.val t.leaves := by
  let p := gather a t []
  have h := gather_valid a t []
  have hpre := positive_deficits R p.cuts p.loose (by simpa [p] using h.ordered)
  exact (rank_equiv R (fun _ => h.accounts.mem_iff)) ▸ hpre

structure Sized (a b : Nat) (p : Groups α) : Prop where
  root_size : p.loose.length ≤ b
  cut_sizes : ∀ e ∈ p.cuts, a ≤ e.piece.length ∧ e.piece.length ≤ b

private theorem child_size {a b : Nat} (ha : 0 < a) {p : Groups α} {s out : List α}
    (h : Sized a b p) :
    Sized a b (finishChild a s out p) ∧ (finishChild a s out p).loose.length < a := by
  unfold finishChild
  split
  case isTrue hcut =>
    refine ⟨⟨Nat.zero_le _, ?_⟩, ha⟩
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨hcut, h.root_size⟩
    · exact h.cut_sizes e he
  case isFalse hsmall => exact ⟨h, Nat.lt_of_not_ge hsmall⟩

theorem gather_sized (t : Tree α) (out : List α) {a b : Nat}
    (ha : 0 < a) (hb : 0 < b) (width : 2*(a-1) ≤ b) : Sized a b (gather a t out) := by
  induction t generalizing out with
  | leaf x => exact ⟨hb, by simp [gather]⟩
  | fork l r il ir =>
    have ⟨hl, sl⟩ := child_size (s := l.leaves) (out := r.leaves ++ out) ha (il (r.leaves ++ out))
    have ⟨hr, sr⟩ := child_size (s := r.leaves) (out := l.leaves ++ out) ha (ir (l.leaves ++ out))
    constructor
    · simp only [gather, joinGroups, List.length_append]
      omega
    · intro e he
      exact (List.mem_append.mp he).elim (hl.cut_sizes e) (hr.cut_sizes e)

private theorem piece_sublist (es : List (Cut α)) {e : Cut α} (he : e ∈ es) :
    e.piece.Sublist (es.flatMap Cut.piece) := by
  induction es with
  | nil => contradiction
  | cons c es ih =>
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

private theorem sum_lengths (es : List (Cut α)) (d : Nat) (f : Cut α → Nat)
    (h : ∀ e ∈ es, f e = d * e.piece.length) :
    sumCuts f es = d * (es.flatMap Cut.piece).length := by
  induction es with
  | nil => simp [sumCuts]
  | cons c es ih =>
    simp only [sumCuts, List.flatMap_cons, List.length_append, Nat.mul_add]
    rw [h c (by simp), ih (fun e he => h e (by simp [he]))]

private theorem many_sites (es : List (Cut α)) (a : Nat) (h : ∀ e ∈ es, a ≤ e.piece.length) :
    a * es.length ≤ (es.flatMap Cut.piece).length := by
  induction es with
  | nil => simp
  | cons c es ih =>
    have hi := ih (fun e he => h e (by simp [he]))
    have hc := h c (by simp)
    simp only [List.length_cons, Nat.mul_succ, List.flatMap_cons, List.length_append]
    omega

private theorem sum_cap (es : List (Cut α)) (f : Cut α → Nat) (W : Nat)
    (h : ∀ e ∈ es, f e ≤ W) : sumCuts f es ≤ es.length * W := by
  induction es with
  | nil => simp [sumCuts]
  | cons c es ih =>
    have hi := ih (fun e he => h e (by simp [he]))
    have hc := h c (by simp)
    simp only [sumCuts, List.length_cons, Nat.succ_mul]
    omega

/-- With local rank d per star and global rank at most N, this is the division-free
form of W ≥ a(d−N/n) for the width of the original tree edges. -/
theorem tree_width (R : Rank α) (t : Tree α) {a b d N W : Nat}
    (ha : 0 < a) (hb : 0 < b) (width : 2*(a-1) ≤ b) (distinct : t.leaves.Nodup)
    (small : ∀ xs : List α, xs.Nodup → xs ⊆ t.leaves → xs.length ≤ b → R.val xs = d * xs.length)
    (globalRank : R.val t.leaves ≤ N)
    (cap : ∀ e ∈ (gather a t []).cuts, edgeWidth R e ≤ W) :
    a * (d * t.leaves.length - N) ≤ t.leaves.length * W := by
  let p := gather a t []
  have valid := gather_valid a t []
  have sz := gather_sized t [] ha hb width
  have acc : p.all.Perm t.leaves := valid.accounts
  have distinctAll := acc.nodup_iff.mpr distinct
  have named {xs : List α} (h : xs.Sublist p.all) (hlen : xs.length ≤ b) :
      R.val xs = d * xs.length :=
    small xs (h.nodup distinctAll) (List.Subset.trans h.subset (fun _ hx => acc.mem_iff.mp hx)) hlen
  have rootRank := named (List.sublist_append_left p.loose (p.cuts.flatMap Cut.piece)) sz.root_size
  have pieceRank (e : Cut α) (he : e ∈ p.cuts) : R.val e.piece = d * e.piece.length :=
    named ((piece_sublist p.cuts he).trans (List.sublist_append_right _ _)) (sz.cut_sizes e he).2
  have sumRank := sum_lengths p.cuts d (fun e => R.val e.piece) pieceRank
  have total : p.loose.length + (p.cuts.flatMap Cut.piece).length = t.leaves.length := by
    simpa [Groups.all] using acc.length_eq
  have charged : d*t.leaves.length ≤ R.val t.leaves + sumCuts (edgeWidth R) p.cuts := by
    have h := tree_rank_deficit R a t
    change R.val p.loose + sumCuts (fun e => R.val e.piece) p.cuts ≤ _ at h
    rwa [rootRank, sumRank, ← Nat.mul_add, total] at h
  have hc := sum_cap p.cuts (edgeWidth R) W cap
  have capDef : d*t.leaves.length - N ≤ p.cuts.length*W := by omega
  have sites := many_sites p.cuts a (fun e he => (sz.cut_sizes e he).1)
  have count : a*p.cuts.length ≤ t.leaves.length := by omega
  calc
    _ ≤ a*(p.cuts.length*W) := Nat.mul_le_mul_left _ capDef
    _ = (a*p.cuts.length)*W := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ count

end StarTree
