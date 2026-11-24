import PhysicalPnp.ClauseSyndromeGrouping
import Mathlib.Tactic.Linarith

/-! A trace of the actual length-specific list generator, including branches
that do not emit a candidate. This charges recursive frames separately from
the number of promotion comparisons. -/
namespace PhysicalPnp.ClauseSyndrome.Grouping

def frames : ℕ → ℕ → ℕ
  | 0,_=>1
  | _+1,0=>1
  | j+1,m+1=>1+frames j m+frames (j+1) m

def generate : ℕ → List α → (List α→β) → List β → List β × ℕ
  | 0,_,f,acc=>(f []::acc,1)
  | _+1,[],_,acc=>(acc,1)
  | j+1,x::xs,f,acc=>
    let inc := generate j xs (f ∘ List.cons x) acc
    let exc := generate (j+1) xs f inc.1
    (exc.1,1+inc.2+exc.2)

theorem generate_eq (j : ℕ) (xs : List α) (f : List α→β) (acc : List β) :
    generate j xs f acc=(List.sublistsLenAux j xs f acc,frames j xs.length) := by
  induction xs generalizing j f acc with
  | nil=>cases j <;> rfl
  | cons x xs ih=>cases j with
    | zero=>rfl
    | succ j=>simp only [generate,List.sublistsLenAux,ih,List.length_cons,frames]

theorem frames_bound (j d m : ℕ) (size : d≤m) :
    frames j d≤(2*(m+1))^j*(2*d+1) := by
  have one (k : ℕ) : 1≤(2*(m+1))^k := Nat.one_le_pow _ _ (by omega)
  induction d generalizing j with
  | zero=>cases j <;> simp [frames]
          exact one _
  | succ d ih=>
    cases j with
    | zero=>simp [frames]
    | succ j=>
      have skip := ih (j+1) (by omega)
      have take := (ih j (by omega)).trans (show (2*(m+1))^j*(2*d+1)≤(2*(m+1))^(j+1) by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (by omega))
      simp only [frames]
      nlinarith only [skip,take,one (j+1)]

def generationFrames (k : ℕ) (xs : List α) :=
  ((List.range (min k xs.length)).map (fun j=>frames (j+1) xs.length)).sum

/-- A whole pass makes at most k length-specific generator traversals.
Each emitted record carries at most k labels. The additional k range loops,
outer list concatenation, vector lookups and promotion tests are separate. -/
theorem generation_bound (k : ℕ) (xs : List α) (size : xs.length≤m) :
    generationFrames k xs≤k*((2*(m+1))^k*(2*m+1)) ∧
      ((candidates k xs).map List.length).sum≤k*cap m k := by
  constructor
  · let bound := (2*(m+1))^k*(2*m+1)
    have lim (j) (mem : j∈List.range (min k xs.length)) : frames (j+1) xs.length≤bound := by
      have range := List.mem_range.mp mem
      exact (frames_bound (j+1) _ _ size).trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))
    exact (List.sum_le_sum lim).trans (show
      ((List.range (min k xs.length)).map (fun _=>bound)).sum≤k*bound by
        simpa only [List.map_const',List.sum_replicate,List.length_range,smul_eq_mul] using
          Nat.mul_le_mul_right bound (min_le_left _ _))
  · have h (g) (mem : g∈candidates k xs) : g.length≤k := ((mem_candidates ..).mp mem).2.2
    exact (List.sum_le_sum h).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k (candidate_bound k xs size))

end PhysicalPnp.ClauseSyndrome.Grouping
