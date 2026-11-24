import PhysicalPnp.IncidenceBagWorkPruned

/-! The work difference between retaining all attainable masks and retaining
only maximal masks on the same sequence of nice terms. -/
namespace PhysicalPnp.IncidenceBag.Work.Pruned

theorem layer_polynomial (w k : ℕ) : layer w k ≤ 440*(w+1)^3*(k+1)^4 := by
  let v:=(w+1)^3
  let y:=capacity k
  have vp: 0 < v := by dsimp [v]; positivity
  have kp: 0 < (k+1)^2 := by positivity
  have yp : 0 < y := by dsimp [y,capacity]; positivity
  have cap : y ≤ 2*(k+1)^2 := by dsimp [y,capacity]; omega
  have power : y ≤ y^2 := by nlinarith only [Nat.mul_le_mul_left y yp]
  have one : rowCost w+1 ≤ 17*v := by change 16*v+1 ≤ _; omega
  have two : rowCost w+3 ≤ 19*v := by change 16*v+3 ≤ _; omega
  have three : comparison w+1 ≤ 73*v := by change 4*(16*v)+8+1 ≤ _; omega
  have a:=Nat.mul_le_mul one power
  have b:=Nat.mul_le_mul_right (y^2) two
  have c:=Nat.mul_le_mul_right (y^2) three
  have d: 1 ≤ v*y^2 := by change 0 < v*y^2; positivity
  calc layer w k ≤ 110*v*y^2 := by
         change (rowCost w+1)*y+(rowCost w+3)*y^2+(comparison w+1)*y^2+1 ≤ _
         nlinarith only [a,b,c,d]
    _ ≤ 110*v*(2*(k+1)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)
    _ = _ := by dsimp [v]; ring

theorem polynomial (t : Term 0 0) (w k : ℕ) (widthCap : width t ≤ w) (kept : Examples.peak (tree t) ≤ k) :
    (read t).work ≤ nodes t*(440*(w+1)^3*(k+1)^4)+18 :=
  (read_work t w k widthCap kept).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (layer_polynomial ..)) _)

private theorem compact_writes (price : ℕ) (xs : List (Packed v c)) :
    (compact price xs).value.length ≤ (compact price xs).work := by
  induction xs with
  | nil=>simp [compact]
  | cons a as ih=>
    simp only [compact]; split <;> (try simp only [List.length_cons]) <;> omega

theorem exact_writes (t : Term v c) : (Work.report t).value.length ≤ (Work.report t).work := by
  cases t with
  | leaf=>exact le_rfl
  | _=>exact (compact_writes _ _).trans (Nat.le_add_left _ _)

/-- On every member the ordinary reader pays for 2^k different output
records. The dominance reader pays polynomial work on that very term. -/
theorem same_term (k : ℕ) :
    2^k ≤ (Work.report (store (Examples.permissive k))).work ∧
    (report (store (Examples.permissive k))).work ≤ (4*k+1)*(440*(k+2)^3*3^4) := by
  have n:=exact_writes (store (Examples.permissive k))
  rw [Work.row_count,tree_store,Examples.permissive_count] at n
  exact ⟨n,(permissive_work k).trans (Nat.mul_le_mul_left _ (layer_polynomial (k+1) 2))⟩

end PhysicalPnp.IncidenceBag.Work.Pruned
