import PhysicalPnp.ClauseProductMeanDecode

/-! One common, low bias chosen from the input size. The all-false center
fails, but its noisy distribution produces a model with a positive
inverse-polynomial first-moment margin. No variable addresses are needed
when the field values are installed. -/

namespace PhysicalPnp.ProductFieldWideClause

open LocalReferenceSpin (Formula)
open ClauseProductMean (bitMass mean clause decode Bounds)

def formula (positive negative : List (Fin n)) : Formula n :=
  positive.map (·,true) :: negative.map (fun i=>[(i,false)])

theorem energy (positive negative : List (Fin n)) (distinct : positive.Nodup) (e : ℚ) :
    mean (formula positive negative) (fun _=>e) =
      (1-e)^positive.length + negative.length*e := by
  unfold mean formula
  rw [List.map_cons,List.sum_cons,ClauseProductMean.clause_distinct]
  · simp [List.map_map,Function.comp_def,bitMass,ClauseProductMean.unit]
  · simpa only [List.map_map,Function.comp_def,List.map_id'] using distinct

def error (k : ℕ) : ℚ := 1/(2*((k:ℚ)+1)^2)

theorem admissible (k : ℕ) : 0<error k ∧ error k<1 := by
  unfold error
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (k:ℚ),Nat.cast_nonneg (α:=ℚ) k]

private theorem curvature (r : ℕ) (e : ℚ) (lo : 0≤e) (hi : e≤1) :
    (1-e)^r ≤ 1-(r:ℚ)*e+(r:ℚ)^2*e^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ]
    calc
      _ ≤ (1-(r:ℚ)*e+(r:ℚ)^2*e^2)*(1-e) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hi)
      _ ≤ _ := by
        have a : 0≤((r:ℚ)+1)*e^2 := by positivity
        have b : 0≤(r:ℚ)^2*e^3 := by positivity
        nlinarith only [a,b]

theorem margin (positive negative : List (Fin n)) (distinct : positive.Nodup)
    (arity : positive.length=negative.length+1) :
    mean (formula positive negative) (fun _=>error negative.length) ≤ 1-error negative.length/2 := by
  let k := negative.length
  let e := error k
  have convex := curvature (k+1) e (admissible k).1.le (admissible k).2.le
  have scale : ((k:ℚ)+1)^2*e=1/2 := by
    dsimp [e,error]
    field_simp
    ring
  rw [energy positive negative distinct,arity]
  change (1-e)^(k+1)+(k:ℚ)*e ≤ 1-e/2
  rw [Nat.cast_succ] at convex
  nlinarith only [convex,congrArg (·*e) scale]

theorem center_fails (positive negative : List (Fin n)) :
    (formula positive negative).eval (fun _=>false)=false := by
  simp [formula,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval]

theorem model (positive negative : List (Fin n)) (distinct : positive.Nodup)
    (arity : positive.length=negative.length+1) :
    let F := formula positive negative
    let p : Fin n→ℚ := fun _=>error negative.length
    F.eval (decode F p)=true ∧ IsingImprovement.weight F (EqualityChainCut.candidate F (decode F p)) = -2 := by
  let F := formula positive negative
  let p : Fin n→ℚ := fun _=>error negative.length
  have valid : Bounds p := fun _=>⟨(admissible _).1.le,(admissible _).2.le⟩
  have good : mean F p < 1 := by
    have m := margin positive negative distinct arity
    change mean F p ≤ 1-error negative.length/2 at m
    linarith [(admissible negative.length).1]
  exact ⟨ClauseProductMean.decode_model F p valid good,ClauseProductMean.decode_cut F p valid good⟩

end PhysicalPnp.ProductFieldWideClause
