import PhysicalPnp.ClauseSyndromePortfolio

/-! Common indexed upper bound for the selected search stage. The three
exponents are computable from public data before searching for a witness. -/
namespace PhysicalPnp.ClauseSyndrome.Portfolio

open Independent (basis)
open Independent.Indexed (dictionary elimination)

/-- The fiber budget is affine in the number of candidate words. -/
theorem fiber_scale (r m k d : ℕ) :
    Fiber.Indexed.budget r m k d≤2^d*Fiber.Indexed.budget r m k 0 := by
  let fixed:=dictionary r m+64*(r+1)^2*((k+1)*3+2*k^2)+16*(k+1)^2*3
  let step:=64*(r+1)^2*((k+1)*(2*k)+k^2*(2*k))+
    16*(k+1)^2*(k+2*k)+Axis.Work.budget k m
  have affine (e : ℕ) : Fiber.Indexed.budget r m k e=fixed+2^e*step := by
    unfold Fiber.Indexed.budget Fiber.Indexed.maxQueries Fiber.Indexed.rows elimination fixed step
    ring
  rw [affine d,affine 0,pow_zero,one_mul]
  calc
    fixed+2^d*step ≤ 2^d*fixed+2^d*step := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)) _
    _ = _ := (Nat.mul_add ..).symm

/-- Common polynomial multiplier for the three indexed search meters. -/
def allowance (r m k : ℕ) := max (330*(r+1)^2*(m+1))
    (max (Fiber.Indexed.budget r m k 0) (Avoid.budget r k+Deficient.assignmentBudget r m k))

def report (cs : List (Cell r)) (t : Signal r) : Axis.Work.Run (Option (List Choice)) :=
  let bad:=Deficient.effective cs
  match choose (Cut.width cs) (Fiber.excess (basis cs)) bad.length with
  | .frontier=>
    let s:=Cut.streamReport cs t
    ⟨s.value,s.work⟩
  | .fiber=>Fiber.Indexed.measure cs t
  | .components=>Deficient.measure cs bad t

theorem value (cs : List (Cell r)) (t : Signal r) : (report cs t).value=solve cs t := by
  unfold report solve
  dsimp only
  cases choose (Cut.width cs) (Fiber.excess (basis cs)) (Deficient.effective cs).length <;> rfl

theorem work (cs : List (Cell r)) (t : Signal r) :
    (report cs t).work≤2^(min (Cut.width cs) (min (Fiber.excess (basis cs)) (Deficient.effective cs).length))*
      allowance r cs.length (basis cs).length := by
  let w:=Cut.width cs
  let d:=Fiber.excess (basis cs)
  let h:=(Deficient.effective cs).length
  let k:=(basis cs).length
  let m:=cs.length
  have a : 330*(r+1)^2*(m+1)≤allowance r m k := le_max_left ..
  have b : Fiber.Indexed.budget r m k 0≤allowance r m k := (le_max_left ..).trans (le_max_right ..)
  have c : Avoid.budget r k+Deficient.assignmentBudget r m k≤allowance r m k :=
    (le_max_right ..).trans (le_max_right ..)
  change (report cs t).work≤2^(min w (min d h))*allowance r m k
  rw [←smallest w d h]
  unfold report
  dsimp only
  cases choose w d h with
  | frontier=>
    calc
      _ ≤ 330*(r+1)^2*(m+1)*2^w := Cut.stream_bound cs t
      _ = 2^w*(330*(r+1)^2*(m+1)) := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ a
  | fiber=>
    exact (Fiber.Indexed.bound cs t).trans ((fiber_scale r m k d).trans (Nat.mul_le_mul_left _ b))
  | components=>
    exact (Deficient.measure_work cs _ t).trans (Nat.mul_le_mul_left _ c)

end PhysicalPnp.ClauseSyndrome.Portfolio
