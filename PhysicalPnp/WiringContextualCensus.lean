import PhysicalPnp.WiringContextualRaw

/-! Exact sizes of the ordinary input and its compiled board. In every
projective ternary resolution the three rational matrices are pairwise
orthogonal, including the added compiler rows. -/
namespace PhysicalPnp.WiringContextual.Raw

private def width (i : Fin 40) : ℕ :=
  if i.val=0 then 0 else if i.val<2 then 1 else if i.val<4 then 2 else if i.val<8 then 3
  else if i.val<16 then 4 else if i.val<32 then 5 else 6

private theorem width_exact (i : Fin 40) : SerializedCNFSize.digits i.val=width i := by
  fin_cases i <;> norm_num [width,SerializedCNFSize.digits,Nat.log2]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem input_length : word.length=3535 := by
  rw [word,SerializedCNFSize.exact_size]
  simp only [SerializedCNFSize.length,SerializedCNFSize.body,width_exact]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem source_counts : source.names.length=40 ∧ source.formula.length=120 ∧
    LocalReferenceSpin.literalCount source.formula=270 := by
  unfold source
  rw [packed]
  simp only [LocalReferenceSpin.literalCount,SpectralRawFormula.clause_shape]
  decide +kernel

theorem census : word.length=3535 ∧ source.names.length=40 ∧ source.formula.length=120 ∧
    LocalReferenceSpin.literalCount source.formula=270 ∧ (WiringSATTriples.board word).length=1483 ∧
    WiringSATTriples.ports word=1674 := by
  obtain ⟨a,b,c⟩ := source_counts
  refine ⟨input_length,a,b,c,?_,?_⟩
  · rw [WiringSATTriples.board_length,c,b,a]
  · rw [WiringSATTriples.ports_exact,c,b,a]

/-- Three idempotents resolving the rational identity have zero pair products. -/
theorem pair_zero {a b c : Mat} (pa : a*a=a) (pb : b*b=b) (pc : c*c=c) (partition : a+b+c=1) :
    a*b=0 := by
  have sumsq : (a+b)*(a+b)=a+b := by
    rw [eq_sub_of_add_eq partition]; simp [sub_mul,mul_sub,pc]
  have anti : a*b+b*a=0 := by
    calc
      _ = (a+b)*(a+b)-a-b := by simp only [add_mul,mul_add,pa,pb]; abel
      _ = 0 := by rw [sumsq]; abel
  have left_ : a*b+a*(b*a)=0 := by
    have h := congrArg (fun X : Mat => a*X) anti
    simpa only [mul_add,←mul_assoc,pa,mul_zero] using h
  have right_ : a*(b*a)+b*a=0 := by
    have h := congrArg (fun X : Mat => X*a) anti
    simpa only [add_mul,mul_assoc,pa,zero_mul] using h
  ext i j
  have entry {A B : Mat} (h : A+B=0) : A i j+B i j=0 :=
    congrArg (fun Q : Mat => Q i j) h
  change (a*b) i j=0
  linarith [entry anti,entry left_,entry right_]

theorem compiled_orthogonal (t : SharingCircle.Triple ℕ) (hit : t∈WiringSATTriples.board word) :
    rawProjector t.a*rawProjector t.b=0 ∧ rawProjector t.a*rawProjector t.c=0 ∧
    rawProjector t.b*rawProjector t.c=0 := by
  have a := (raw_model.1 t.a).1
  have b := (raw_model.1 t.b).1
  have c := (raw_model.1 t.c).1
  have sum_ := raw_model.2 t hit
  exact ⟨pair_zero a b c sum_,pair_zero a c b (by rw [add_right_comm];exact sum_),
    pair_zero b c a (by rw [add_comm,←add_assoc];exact sum_)⟩

end PhysicalPnp.WiringContextual.Raw
