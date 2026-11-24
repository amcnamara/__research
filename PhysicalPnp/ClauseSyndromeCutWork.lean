import PhysicalPnp.ClauseSyndromeCut

/-! Indexed work for the actual ordered reader. The ledger charges list traversal,
set membership and copying, bucket partition, and final witness reversal.
Each key has at most r coordinates and each history is extended by one cons. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

theorem candidate_count (c : Cell r) (future t : Signal r) (xs : List (Entry r)) :
    (candidates c future t xs).length ≤ 3*xs.length := by
  induction xs with
  | nil => simp [candidates]
  | cons e xs ih =>
    change (_ ++ candidates c future t xs).length≤3*(xs.length+1)
    rw [List.length_append]
    have small := List.length_filterMap_le (f:=extend c future (scope c\future)
      (t∩(scope c\future)) e) (l:=options)
    have count : options.length=3 := rfl
    dsimp only at *
    omega

theorem advance_work (c : Cell r) (future t : Signal r) (xs : List (Entry r)) :
    (advance c future t xs).work ≤ 150*(r+1)^2*(xs.length+1) := by
  have base := radix_work (List.finRange r) (candidates c future t xs)
  rw [List.length_finRange] at base
  have sum := (Nat.add_le_add_left
    (Nat.mul_le_mul_left (8*(r+1)*r) (candidate_count c future t xs)) 1)
  change (radix ..).work+100*(r+1)^2*(xs.length+1)≤_
  have bound := base.trans sum
  nlinarith only [bound,Nat.zero_le (r*r*xs.length),Nat.zero_le (r*xs.length)]

/-- Uniform charge for a nonterminal layer. It also pays for recomputing the
remaining support from its list, so no precomputed last-occurrence oracle is needed. -/
def layerBudget (all : List (Cell r)) :=
  400*(r+1)^2*((all.length+1)*2^(width all))

private theorem step_budget (all pre : List (Cell r)) (c : Cell r) (cs post : List (Cell r))
    (t : Signal r) (xs : List (Entry r)) (eq : all=pre++(c::cs)++post)
    (ok : Correct pre (c::cs++post) t xs) :
    (advance c (support (cs++post)) t xs).work+12*(r+1)^2*(cs.length+post.length+1)
      ≤ layerBudget all := by
  let B := (all.length+1)*2^(width all)
  have one : 1≤2^(width all) := Nat.one_le_pow _ _ (by decide)
  have w : (bag pre (c::cs++post)).card≤width all := by
    simpa [eq,List.append_assoc] using width_at pre (c::cs++post)
  have keys := (rows_bound _ _ _ _ ok).trans (Nat.pow_le_pow_right (by decide : 0<2) w)
  have pB : 2^(width all) ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have nB : all.length+1 ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hlen : all.length=pre.length+1+cs.length+post.length := by simp [eq]; omega
  have bank : xs.length+1≤2*B := by omega
  have tailN : cs.length+post.length+1≤B := by omega
  calc
    _ ≤ 150*(r+1)^2*(2*B)+12*(r+1)^2*B := Nat.add_le_add
      ((advance_work ..).trans (Nat.mul_le_mul_left _ bank)) (Nat.mul_le_mul_left _ tailN)
    _ ≤ 400*(r+1)^2*B := by nlinarith only [Nat.zero_le ((r+1)^2*B)]

private theorem sweep_work (all pre todo post : List (Cell r)) (t : Signal r) (xs : List (Entry r))
    (eq : all=pre++todo++post) (ok : Correct pre (todo++post) t xs) :
    (sweep post t todo xs).work ≤ 1+todo.length*layerBudget all := by
  induction todo generalizing pre xs with
  | nil => simp [sweep]
  | cons c cs ih =>
    have step := advance_correct pre c (cs++post) t xs ok
    have tail := ih (pre++[c]) _ (by simpa [List.append_assoc] using eq) step
    have bound := step_budget all pre c cs post t xs eq ok
    change _ + (_ + _) ≤ 1+(cs.length+1)*layerBudget all
    rw [Nat.add_mul,one_mul]
    omega

structure Result where
  value : Option (List Choice)
  work : ℕ

/-- The separately metered entry includes initial support computation and the
reverse scan producing the witness in the original order. -/
def report (cs : List (Cell r)) (t : Signal r) : Result :=
  let done := atCut cs [] t
  ⟨done.rows.head?.map (fun e=>e.history.reverse),
   done.work+20*(r+1)^2*(cs.length+1)⟩

theorem report_value (cs : List (Cell r)) (t : Signal r) : (report cs t).value=solve cs t := rfl

theorem report_work (cs : List (Cell r)) (t : Signal r) :
    (report cs t).work ≤ 421*(r+1)^2*(cs.length+1)^2*2^(width cs) := by
  have main := sweep_work cs [] cs [] t (seed (cs++[]) t) (by simp)
    (by simpa only [List.append_nil] using seed_correct cs t)
  have one : 1≤2^(width cs) := Nat.one_le_pow _ _ (by decide)
  change (sweep [] t cs (seed (cs++[]) t)).work + 20*(r+1)^2*(cs.length+1) ≤ _
  have A : 1≤(r+1)^2 := Nat.one_le_pow _ _ (by omega)
  have B : 1≤cs.length+1 := by omega
  have last : 1+20*(r+1)^2*(cs.length+1) ≤ 21*(r+1)^2*(cs.length+1)*2^(width cs) := by
    have prod := Nat.mul_le_mul A B
    calc
      _ ≤ 21*(r+1)^2*(cs.length+1) := by nlinarith only [prod]
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ (cs.length*layerBudget cs)+(1+20*(r+1)^2*(cs.length+1)) := by omega
    _ ≤ (cs.length*layerBudget cs)+21*(r+1)^2*(cs.length+1)*2^(width cs) :=
      Nat.add_le_add_left last _
    _ = (400*cs.length+21)*((r+1)^2*(cs.length+1)*2^width cs) := by unfold layerBudget; ring
    _ ≤ (421*(cs.length+1))*((r+1)^2*(cs.length+1)*2^width cs) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end PhysicalPnp.ClauseSyndrome.Cut
