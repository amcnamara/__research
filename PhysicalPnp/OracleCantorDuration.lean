import PhysicalPnp.OracleCantorSampler
import PhysicalPnp.OracleCantorShots

/-! A fixed budget of fair coin pairs gives an exact address horizon for
the sampling experiment, independently of subsequent readout precision. -/
namespace PhysicalPnp.OracleCantorCode.Fair

open OraclePhysical (Oracle unary)

theorem mem_records (s : List Pair) (n : ℕ) : s∈records n ↔ s.length=n := by
  induction n generalizing s with
  | zero => simp [records]
  | succ n ih =>
    cases s with
    | nil => simp [records]
    | cons p s =>
      rcases p with ⟨x,y⟩
      cases x <;> cases y <;> simp [records,ih]

private theorem address_range (i : ℕ) (s : List Pair) (w : Word) (observed : draw i s=some w) :
    i ≤ rank w ∧ rank w < i+s.length := by
  induction s generalizing i with
  | nil => simp [draw] at observed
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    cases x <;> cases y
    · obtain ⟨low,high⟩ := ih (i+1) observed
      simp only [List.length_cons]; omega
    · have eq := Option.some.inj observed
      rw [←eq,rank_unrank]; simp
    · have eq := Option.some.inj observed
      rw [←eq,rank_unrank]; simp
    · obtain ⟨low,high⟩ := ih i observed
      simp only [List.length_cons]; omega

private theorem advance_to (i k : ℕ) (rest : List Pair) :
    draw i (List.replicate k (false,false) ++ (false,true)::rest) = some (unrank (i+k)) := by
  induction k generalizing i with
  | zero => simp [draw]
  | succ k ih => rw [List.replicate_succ,List.cons_append,draw,ih,Nat.add_right_comm]; rfl

/-- Every queried position is reachable, and reaching rank j first takes
j+1 pairs when starting at zero. -/
theorem support_iff (i n : ℕ) (w : Word) :
    (∃ s ∈ records n, draw i s = some w) ↔ i ≤ rank w ∧ rank w < i+n := by
  constructor
  · rintro ⟨s,inside,h⟩
    simpa only [(mem_records s n).mp inside] using address_range i s w h
  · rintro ⟨low,high⟩
    let k := rank w-i
    let rest := List.replicate (n-k-1) (true,true)
    refine ⟨List.replicate k (false,false) ++ (false,true)::rest, (mem_records ..).mpr ?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_replicate,rest,k]; omega
    · rw [advance_to,show i+k=rank w by dsimp [k]; omega,unrank_rank]

theorem first_address_time (n m : ℕ) :
    (∃ s∈records m, draw 0 s=some (unary n)) ↔ 2^n≤m := by
  rw [support_iff]
  have r := first_rank n
  omega

/-- Once the number of coin pairs is capped, even the exact probability
of this experiment depends only on these finitely many addressed bits. -/
theorem cutoff_counts (a b : Oracle) (n : ℕ) (same : ∀ w : Word,rank w<n → a w=b w) :
    hits (yes a) n 0 = hits (yes b) n 0 := by
  apply List.countP_congr
  intro s inside
  cases result : draw 0 s with
  | none => simp [yes,result]
  | some w =>
    have range := (support_iff 0 n w).mp ⟨s,inside,result⟩
    simp [yes,result,same w (by simpa using range.2)]

end PhysicalPnp.OracleCantorCode.Fair
