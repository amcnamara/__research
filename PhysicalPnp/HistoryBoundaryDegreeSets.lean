import PhysicalPnp.HistoryBoundaryDegree

/-! Enumerate the hitting inputs by increasing Hamming weight. The exact
count is also a worst-case lower bound when the response is specified only
by its replies to the experimenter's probes. -/
namespace PhysicalPnp.HistoryBoundaryDegree

def layer (n i : ℕ) : List (Support n) :=
  (ClauseTriplePins.positions n i).map Subtype.val

@[simp] theorem mem_layer (s : Support n) (i : ℕ) : s ∈ layer n i ↔ s.card = i := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact q.property
  · intro h
    exact List.mem_map.mpr ⟨⟨s,h⟩,ClauseTriplePins.mem_positions _,rfl⟩

theorem layer_nodup (n i : ℕ) : (layer n i).Nodup :=
  (ClauseTriplePins.positions_nodup n i).map Subtype.val_injective

theorem layer_length (n i : ℕ) : (layer n i).length = n.choose i := by
  rw [layer,List.length_map,←List.toFinset_card_of_nodup (ClauseTriplePins.positions_nodup n i)]
  have allRows : (ClauseTriplePins.positions n i).toFinset = Finset.univ := by ext; simp
  rw [allRows,Finset.card_univ,ClauseTriplePins.position_count]

def candidates (n : ℕ) : ℕ → List (Support n)
  | 0 => layer n 0
  | k+1 => candidates n k ++ layer n (k+1)

def count (n k : ℕ) := ∑ i ∈ Finset.range (k+1), n.choose i

@[simp] theorem mem_candidates (s : Support n) (k : ℕ) : s ∈ candidates n k ↔ s.card ≤ k := by
  induction k with
  | zero => simp [candidates]
  | succ k ih => rw [candidates,List.mem_append,ih,mem_layer]; omega

theorem nodup (n k : ℕ) : (candidates n k).Nodup := by
  induction k with
  | zero => exact layer_nodup n 0
  | succ k ih =>
    rw [candidates,List.nodup_append]
    refine ⟨ih,layer_nodup _ _,?_⟩
    intro s hs ht
    have a := (mem_candidates s k).mp hs
    have b := (mem_layer s (k+1)).mp ht
    omega

theorem trials_count (n k : ℕ) : (candidates n k).length = count n k := by
  induction k with
  | zero => simp [candidates,count,layer_length]
  | succ k ih => simp only [candidates,List.length_append,ih,layer_length,count,Finset.sum_range_succ]

theorem count_bound (n k : ℕ) : count n k ≤ (k+1)*(n+1)^k := by
  calc
    count n k ≤ ∑ _i ∈ Finset.range (k+1), (n+1)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have small : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (Nat.choose_le_pow n i).trans ((Nat.pow_le_pow_left (by omega : n ≤ n+1) i).trans
        (Nat.pow_le_pow_right (by omega) small))
    _ = _ := by simp

def find (f : Bits n → Bool) (k : ℕ) : Option (Support n) :=
  (candidates n k).find? (fun s => f (vector s))

theorem find_sound (f : Bits n → Bool) (k : ℕ) (s : Support n) (found : find f k = some s) :
    s.card ≤ k ∧ f (vector s)=true :=
  ⟨(mem_candidates s k).mp (List.mem_of_find?_eq_some found),List.find?_some (p := fun v => f (vector v)) found⟩

theorem find_complete (f : Bits n → Bool) (k : ℕ) (degree : DegreeAtMost f k) :
    (find f k).isSome=true ↔ ∃ x, f x=true := by
  rw [find,List.find?_isSome]
  constructor
  · rintro ⟨s,_,hit⟩
    exact ⟨vector s, hit⟩
  · rintro ⟨x,hit⟩
    obtain ⟨s,_,small,yes⟩ := low_weight f k degree x hit
    exact ⟨s,(mem_candidates s k).mpr small,yes⟩

/-- Even arbitrary adaptive parity queries to the unknown coefficient table
need this many replies along the identically-zero branch. A point evaluation
at support a is the special coefficient mask a.powerset. -/
theorem adaptive_budget (n k : ℕ) (r : ParityQueries.Reader (Support n))
    (correct : ∀ p : Polynomial n, Bounded p k →
      (ParityQueries.verdict r p=true ↔ ∃ a, value p a=true)) :
    count n k ≤ (ParityQueries.transcript (∅ : Polynomial n) r).length := by
  classical
  let pool := (candidates n k).toFinset
  have size : pool.card = count n k :=
    (List.toFinset_card_of_nodup (nodup n k)).trans (trials_count n k)
  by_contra! short
  obtain ⟨p,inside,nonempty,_,_,same⟩ := ParityQueries.sparse_transcript r pool (by rwa [size])
  have bounded : Bounded p k := fun s hs => (mem_candidates s k).mp (List.mem_toFinset.mp (inside hs))
  have yes := (correct p bounded).mpr ((satisfiable_iff p).mpr nonempty)
  have empty := (satisfiable_iff (∅ : Polynomial n)).mp
    ((correct ∅ (by simp [Bounded])).mp (same ▸ yes))
  exact Finset.not_nonempty_empty empty

/-- A tree queries one chosen boundary word at each node. Its second
component counts only the trajectory verdicts actually requested. -/
abbrev TrialTree (n : ℕ) := PhaseLeafCount.Tree (Support n) Bool

def pointRun : TrialTree n → (Support n → Bool) → Bool × ℕ
  | .leaf b, _ => (b,0)
  | .node s l h, f =>
    let next := if f s then pointRun h f else pointRun l f
    (next.1,next.2+1)

private def masks : TrialTree n → ParityQueries.Reader (Support n)
  | .leaf b => .leaf b
  | .node s l h => .node s.powerset (masks l) (masks h)

private theorem point_model (r : TrialTree n) (p : Polynomial n) :
    ParityQueries.verdict (masks r) p = (pointRun r (value p)).1 ∧
    (ParityQueries.transcript p (masks r)).length = (pointRun r (value p)).2 := by
  induction r with
  | leaf b => exact ⟨rfl,rfl⟩
  | node s l h il ih =>
    have test : ParityQueries.reply p s.powerset = value p s := rfl
    cases b : value p s
    · simpa [masks,ParityQueries.verdict,PhaseLeafCount.Tree.eval,ParityQueries.transcript,
        pointRun,test,b] using il
    · simpa [masks,ParityQueries.verdict,PhaseLeafCount.Tree.eval,ParityQueries.transcript,
        pointRun,test,b] using ih

theorem adaptive_point_minimum (r : TrialTree n) (k : ℕ)
    (correct : ∀ p : Polynomial n, Bounded p k →
      ((pointRun r (value p)).1=true ↔ ∃ a, value p a=true)) :
    count n k ≤ (pointRun r (fun _ => false)).2 := by
  have size := adaptive_budget n k (masks r) (fun p degree => by
    rw [(point_model r p).1]
    exact correct p degree)
  rw [(point_model r ∅).2] at size
  have zero : value (∅ : Polynomial n) = fun _ => false :=
    funext fun s => ParityQueries.reply_empty s.powerset
  rwa [zero] at size

end PhysicalPnp.HistoryBoundaryDegree
