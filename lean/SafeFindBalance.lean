import SafeFindFold

/-! Reindex right inputs separately for each label. This proves
cancellation on the actual graph, including parallel incidences. -/
namespace SafeFind.Strip

abbrev Labels := Point → ℕ → ℕ

def Small (a : ℕ) (f : Labels) :=
  ∀ p, Inside a p → ∀ k, k<9 → f p k ≤ modulus a

def totalOn (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

variable {n m a k : ℕ} {f : Labels}

theorem congr_total {u v : ℕ → ℕ} (e : ∀ i, i<n → u i=v i) :
    totalOn n u = totalOn n v := by
  unfold totalOn
  rw [List.map_congr_left (f:=u) (g:=v) (fun i h => e i (List.mem_range.mp h))]

theorem total_add (n : ℕ) (u v : ℕ → ℕ) :
    totalOn n (fun i => u i + v i) = totalOn n u + totalOn n v :=
  List.sum_map_add

theorem total_const (n c : ℕ) : totalOn n (fun _ => c) = n*c := by
  simp [totalOn,List.map_const',List.sum_replicate]

theorem total_succ (n : ℕ) (u : ℕ → ℕ) :
    totalOn (n+1) u = totalOn n u + u n := List.sum_range_succ u n

theorem exchange (n m : ℕ) (u : ℕ → ℕ → ℕ) :
    totalOn n (fun i => totalOn m (u i)) =
    totalOn m (fun j => totalOn n (fun i => u i j)) := by
  induction m with
  | zero => simp [totalOn]
  | succ m ih => simp only [total_succ,total_add,ih]

theorem multiples {u : ℕ → ℕ} (e : ∀ i, i<n → m ∣ u i) :
    m ∣ totalOn n u := by
  induction n with
  | zero => simp [totalOn]
  | succ n ih =>
    rw [total_succ]
    exact Nat.dvd_add (ih (fun i h => e i (by omega))) (e _ (by omega))

theorem small_total {u : ℕ → ℕ} (e : ∀ i, i<n → u i ≤ m) :
    totalOn n u ≤ n*m := by
  simpa only [List.length_range] using sum_cost (List.range n) u m
    (fun i h => e i (List.mem_range.mp h))

theorem no_total {u : ℕ → ℕ} (e : totalOn n u = 0) {i : ℕ} (hi : i<n) : u i=0 :=
  (List.sum_eq_zero_iff.mp e) _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩)

theorem permutation (ha : 0<a) (hk : k<9) :
    List.Perm ((List.range (area a)).map fun i => site a (src a (here a i) k))
      (List.range (area a)) := by
  have undo (i : ℕ) (hi : i<area a) :
      site a (dest a (here a (site a (src a (here a i) k))) k) = i := by
    have h := inside_here ha hi
    rw [here_site (in_src h _),dest_src h hk,site_here]
  have inj : ∀ i ∈ List.range (area a), ∀ j ∈ List.range (area a),
      site a (src a (here a i) k) = site a (src a (here a j) k) → i=j := by
    intro i hi j hj eq
    have w := undo i (List.mem_range.mp hi)
    rw [eq,undo j (List.mem_range.mp hj)] at w
    exact w.symm
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.map_on inj) List.nodup_range).mpr
  intro j
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact site_lt (in_src (inside_here ha h) _)
  · intro h
    have t := inside_here ha h
    refine ⟨_, site_lt (in_dest t k),?_⟩
    rw [here_site (in_dest t k),src_dest t hk, site_here]

theorem reindex (ha : 0<a) (hk : k<9) (u : Point → ℕ) :
    totalOn (area a) (fun i => u (src a (here a i) k)) =
    totalOn (area a) (fun i => u (here a i)) := by
  have r := ((permutation ha hk).map (fun i => u (here a i))).sum_eq
  rw [List.map_map] at r
  refine Eq.trans (congr_total ?_) r
  intro i hi
  simp only [Function.comp_apply,here_site (in_src (inside_here ha hi) k)]

theorem label_balance (ha : 0<a) (sf : Small a f) (hk : k<9) :
    totalOn (area a) (fun i => f (here a i) k) +
    totalOn (area a) (fun i => modulus a - f (src a (here a i) k) k) =
      area a * modulus a := by
  rw [reindex ha hk (fun p => modulus a - f p k),← total_add,← total_const]
  exact congr_total (fun i hi => Nat.add_sub_of_le (sf _ (inside_here ha hi) k hk))

theorem balanced (ha : 0<a) (sf : Small a f) :
    modulus a ∣ totalOn (area a) (fun i => sumOut (here a i) f) +
      totalOn (area a) (fun i => sumIn a (here a i) f) := by
  change modulus a ∣ totalOn (area a) (fun i => totalOn 9 (f (here a i))) +
    totalOn (area a) (fun i => totalOn 9
      (fun k => modulus a - f (src a (here a i) k) k))
  rw [exchange (area a) 9,exchange (area a) 9,← total_add]
  apply multiples
  intro k hk
  rw [label_balance ha sf hk]
  exact dvd_mul_left _ _

#print axioms balanced
end SafeFind.Strip
