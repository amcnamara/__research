import PhysicalPnp.HistoryWriterHorn
import PhysicalPnp.HistoryWriterReduction

/-! The time-zero certificate choices compared to the ordinary propagation
clauses in the space-time rectangle. No additional clock padding is needed
for this square-root bound. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat Logical LocalCNF

private theorem length_each (f : Fin n → CNF α) (v : ℕ) (h : ∀ i, (f i).length = v) :
    (each f).length = n*v := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    rw [each,List.ofFn_succ,List.flatten_cons,List.length_append,h 0,Nat.succ_mul]
    change v + (each fun i => f i.succ).length = _
    rw [ih _ (fun i => h i.succ),Nat.add_comm]

/-- Exactly one signed implication per time, column and possible triple
of incoming cell states. -/
theorem transition_clauses (D : LocalDevice) (e : D.State ≃ Fin k) (d : ℕ) :
    (Tuple.formula e D.tick d).length = d*(2*d-1)*k^3 := by
  simp only [Tuple.formula,CNF.relabel,List.length_map,transitions]
  calc
    _ = d*((2*d-1)*(k*(k*(k*1)))) := by
      repeat' (apply length_each; intro)
      rfl
    _ = _ := by ring

theorem quadratic (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) (large : 2*w < d) :
    let F := BinarySATRaw.meaning (raw D e x w d z)
    (exceptions F)^2 < (Tuple.formula e D.tick d).length ∧ (Tuple.formula e D.tick d).length ≤ F.length := by
  have width : d ≤ 2*d-1 := by omega
  have states := (e (D.load false .blank)).isLt
  have cube : 1 ≤ k^3 := Nat.one_le_pow _ _ (by omega)
  have area : d^2 ≤ d*(2*d-1)*k^3 := calc
    d^2 = d*d*1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left d width) cube
  simp only [(profile D e x w d z).1]
  constructor
  · rw [transition_clauses]
    exact (Nat.pow_lt_pow_left large (by decide : 2 ≠ 0)).trans_le area
  · simp only [BinarySATRaw.meaning,raw,List.length_map,List.length_append]
    omega

/-- The ordinary uniform writer already has sub-square-root many non-Horn
clauses: their square is strictly below the number of transition clauses. -/
theorem ordinary (V : Machine) (s t : Polynomial ℕ) (x : Word) :
    ∃ F, HistoryCNF.parse (Reduction.output V s t x) = some F ∧ widthFour F ∧ (exceptions F)^2 < F.length := by
  let n := x.length
  let w := s.eval n
  let u := t.eval n
  let d := 2*(u+n+w+1)+1
  let z := 2*u+n+w+3
  have shape := profile V.device (HistoryCNF.siteIndex V) x w d z
  have geom := quadratic V.device (HistoryCNF.siteIndex V) x w d z (by dsimp [d]; omega)
  exact ⟨_,Logical.parse ..,shape.2.1,geom.1.trans_le geom.2⟩

end PhysicalPnp.HistoryWriter.Horn
