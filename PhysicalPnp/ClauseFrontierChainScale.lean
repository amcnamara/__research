import PhysicalPnp.ClauseFrontierGrowth
import PhysicalPnp.ClauseFrontierProjectionRun
import PhysicalPnp.ClauseOverlapLadderShape

/-! Price an exact physical continuation table in the original length of
a serialized proper 3-CNF. The same public predicate has an executable
one-bit streaming representation. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
open ClauseOverlapLadder (count total)
open ProjectionRun (source hiddenKeys publicList actual)

def sourceWord (n : ℕ) := HistoryCNF.serialize (source n)

theorem source_records (n : ℕ) : LocalCNF.records (source n) = 32*n+64 := by
  have size {β : Type} (F : CNF β) : LocalCNF.records F = F.length + (F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons c F ih => change 1+c.length+LocalCNF.records F=F.length+1+(c.length+(F.map List.length).sum)
                     omega
  rw [size,source,ClauseOverlapLadder.clause_count,ClauseOverlapLadder.literal_count]
  omega

theorem source_size (n : ℕ) : (sourceWord n).length+1 ≤ 2048*(n+1)^2 := by
  have bits := HistoryCNF.serialize_length (source n)
  have idx : (count n).size ≤ count n := Nat.size_le.mpr Nat.lt_two_pow_self
  have term : 2*(count n).size+3 ≤ 2*(3*n+6)+3 := by
    have named := idx.trans_eq (ClauseOverlapLadder.count_eq n)
    omega
  change (sourceWord n).length ≤ 1+(2*(count n).size+3)*LocalCNF.records (source n) at bits
  rw [source_records] at bits
  have raw := bits.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (32*n+64) term) 1)
  nlinarith

/-- A single Boolean state, one update per public input coordinate. -/
def scan (q : Bool) (xs : List Bool) := xs.foldl Bool.xor q

theorem scan_correct (q : Bool) (x : Fin n → Bool) :
    scan q (List.ofFn x) = (q ^^ total x) := by
  induction n generalizing q with
  | zero => simp [scan,total]
  | succ n ih =>
    rw [List.ofFn_succ]
    change scan (q ^^ x 0) (List.ofFn (Fin.tail x)) = (q ^^ (x 0 ^^ total (Fin.tail x)))
    rw [ih,Bool.xor_assoc]

private theorem parity_grid (x : Grid t b → Bool) (i : Grid t b) :
    total (flip i x ∘ finProdFinEquiv.symm) = !total (x ∘ finProdFinEquiv.symm) := by
  let e : Grid t b ≃ Fin (t*b) := finProdFinEquiv
  have same : flip i x ∘ e.symm = ClauseOverlapLadder.toggle (x ∘ e.symm) (e i) := by
    funext j
    obtain ⟨z,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,ClauseOverlapLadder.toggle,e.apply_eq_iff_eq]
    by_cases h : z=i
    · subst z
      rw [if_pos rfl]
      exact Function.update_self ..
    · rw [if_neg h]
      exact Function.update_of_ne h ..
  exact same ▸ ClauseOverlapLadder.total_toggle (x ∘ e.symm) (e i)

theorem flat_scale (k C d : ℕ) (degree : d < k) :
    ∃ start : ℕ, ∀ m ≥ start, ∀ fs : List (CNF (Fin (arity k m))),
      (∀ x, accepts fs x = total x) → C*m^d < headers fs := by
  obtain ⟨start,large⟩ := exceeds_scale k C d degree
  refine ⟨start,?_⟩
  intro m hm fs exactCover
  let e : Grid (k*m) ((m+k)^2) ≃ Fin (arity k m) := finProdFinEquiv
  let gs := fs.map (CNF.relabel e.symm)
  have same : headers gs = headers fs := by
    simp [headers,gs,CNF.relabel,List.length_flatten,List.map_map,Function.comp_def]
  rw [←same]
  apply large m hm gs (fun x => total (x ∘ e.symm)) (fun x i => parity_grid x i)
  intro x
  simpa only [gs,List.any_map,Function.comp_def,CNF.eval_relabel,accepts] using exactCover (x ∘ e.symm)

def scaleFactor (k : ℕ) := 2048*(k*(k+1)^2+1)^2

theorem scale_size (k m : ℕ) (positive : 0 < m) :
    (sourceWord (arity k m)).length+1 ≤ scaleFactor k*m^6 := by
  have km : k ≤ k*m := Nat.le_mul_of_pos_right _ positive
  have width : m+k ≤ (k+1)*m := by rw [Nat.add_mul]; omega
  have points := Nat.mul_le_mul_left (k*m) (Nat.pow_le_pow_left width 2)
  have pm : 1 ≤ m^3 := Nat.pow_pos positive
  have totalPoints : arity k m + 1 ≤ (k*(k+1)^2+1)*m^3 := by
    rw [show (k*(k+1)^2+1)*m^3 = k*m*((k+1)*m)^2 + m^3 by ring]
    exact Nat.add_le_add points pm
  exact (source_size _).trans ((Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left totalPoints 2)).trans_eq
    (by unfold scaleFactor; ring))

/-- Covers may be chosen separately for every input size with perfect
knowledge of the chain. The proposed budget is in raw file bits. -/
theorem chain_cover (C d : ℕ) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ fs : List (CNF (Fin (arity k m))),
      (∀ x, accepts fs x = total x) →
      C*((sourceWord (arity k m)).length+1)^d < headers fs := by
  let k := 6*d+1
  obtain ⟨N,large⟩ := flat_scale k (C*(scaleFactor k)^d) (6*d) (by omega)
  refine ⟨k,by omega,N+1,?_⟩
  intro m hm fs exactCover
  have bound := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (scale_size k m (by omega)) d)
  have scale : C*(scaleFactor k*m^6)^d = (C*(scaleFactor k)^d)*m^(6*d) := by
    rw [mul_pow,pow_mul,Nat.mul_assoc]
  exact (bound.trans_eq scale).trans_lt (large _ (by omega) fs exactCover)

/-- The lower bound applies at the actual cut for every merge cap and every
ordering of the private variables. -/
theorem executed_projection (C d : ℕ) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ cap : Option ℕ,
      ∀ ks : List (Fin (count (arity k m))), ks.Perm (hiddenKeys (arity k m)) →
      C*((sourceWord (arity k m)).length+1)^d < headers (actual cap ks) := by
  obtain ⟨k,hk,N,large⟩ := chain_cover C d
  refine ⟨k,hk,N,?_⟩
  intro m hm cap ks order
  have lower := large m hm (publicList cap ks) (ProjectionRun.public_exact cap ks order)
  apply lower.trans_le
  unfold headers
  rw [ProjectionRun.public_alternatives]
  simp only [List.length_flatten]
  exact Nat.add_le_add_left (ProjectionRun.public_rows cap ks) _

end PhysicalPnp.ClauseFrontier
