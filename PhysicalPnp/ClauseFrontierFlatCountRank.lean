import PhysicalPnp.ClauseLocalAffineWork

/-! A single materialized Gaussian factorization determines both consistency
of the right-hand side and the codimension of every nonempty solution fiber. -/
namespace PhysicalPnp.ClauseFrontierFlatCount.Rank

open ClauseLocalAffine (Bits Equation lhs rhs)
open ParityBasis (Row add zero evalRows compile)

abbrev Fiber (rows : List (Row n)) (y : Bits rows.length) := {x : Bits n // evalRows rows x=y}
abbrev Range (rows : List (Row n)) := {y : Bits rows.length // ∃x, evalRows rows x=y}

theorem linear (rows : List (Row n)) (x y : Bits n) : evalRows rows (add x y)=add (evalRows rows x) (evalRows rows y) := by
  funext i; apply ParityCutRank.bit.injective
  simp [ParityBasis.evalRows_apply,add,ParityBasis.bit_parity,ParityCutRank.bit_add,Finset.sum_add_distrib]

private theorem involutive (v x : Bits n) : add v (add v x)=x := by funext i; simp [add]

def translate (rows : List (Row n)) (y : Bits rows.length) (v : Bits n) (hv : evalRows rows v=y) :
    Fiber rows y ≃ Fiber rows (zero rows.length) where
  toFun x := ⟨add v x.val,by rw [linear,hv,x.property]; funext i; simp [zero,add]⟩
  invFun x := ⟨add v x.val,by rw [linear,hv,x.property]; funext i; simp [zero,add]⟩
  left_inv x := Subtype.ext (involutive ..)
  right_inv x := Subtype.ext (involutive ..)

theorem zero_card (rows : List (Row n)) :
    Fintype.card (Fiber rows (zero rows.length)) = 2^(n-(compile rows).rank) := by
  classical
  let value (x : Bits n) : Range rows := ⟨evalRows rows x,⟨x,rfl⟩⟩
  have fib (y : Range rows) : Fintype.card {x // value x=y} = Fintype.card (Fiber rows (zero rows.length)) := by
    obtain ⟨v,hv⟩ := y.property
    let e : {x // value x=y} ≃ Fiber rows y.val := Equiv.subtypeEquivRight (fun _=>Subtype.ext_iff)
    exact Fintype.card_congr (e.trans (translate rows y.val v hv))
  have split := Fintype.card_congr (Equiv.sigmaFiberEquiv value).symm
  rw [Fintype.card_sigma] at split
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,fib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at split
  have reach : Fintype.card (Range rows)=2^(compile rows).rank := ParityBasis.image_card rows
  rw [reach] at split
  have total : 2^(compile rows).rank * 2^(n-(compile rows).rank)=2^n := by
    rw [←pow_add,Nat.add_sub_of_le (ParityBasis.rank_le rows)]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (split.symm.trans total.symm)

theorem fiber_card (rows : List (Row n)) (y : Bits rows.length) (v : Bits n) (hv : evalRows rows v=y) :
    Fintype.card (Fiber rows y)=2^(n-(compile rows).rank) :=
  (Fintype.card_congr (translate rows y v hv)).trans (zero_card rows)

/-- Indexed work counts dense input preparation, the pivot ledger, an eager
syndrome, comparison, a rank scan, and at most n+1 output bits. -/
structure Report where
  value : ℕ
  fits : ℕ
  work : ℕ

def report (es : List (Equation n)) : Report :=
  let d := ParityBasis.Dense.report (lhs es)
  let target := rhs es
  let check := ParityBasis.Dense.run d.plan target
  let unit := ClauseLocalAffineWork.prepare n es+ClauseLocalAffineWork.pivotUnits d+
    check.work+5*es.length+2*n+9
  ⟨if check.value=Vector.replicate d.plan.checks false then 1 <<< (n-d.plan.rank) else 0,1,unit⟩

theorem report_fits (es : List (Equation n)) : (report es).fits=1 := rfl

private theorem check_zero (P : ParityBasis.Plan n t) (y : Vector Bool t) :
    (ParityBasis.Dense.run P y).value=Vector.replicate P.checks false ↔ P.syndrome y.get=zero P.checks := by
  have vals : _=P.syndrome y.get := ParityBasis.Dense.run_eq P y
  constructor
  · intro h; rw [←vals,h]; funext i; simp [ParityBasis.Dense.read,zero]
  · intro h
    apply Vector.ext; intro j hj
    have eq := congrFun (vals.trans h) ⟨j,hj⟩
    simpa [ParityBasis.Dense.read,zero] using eq

theorem report_card (es : List (Equation n)) : (report es).value=Fintype.card (Fiber (lhs es) (rhs es).get) := by
  simp only [report,check_zero,Nat.one_shiftLeft]
  rw [ParityBasis.Dense.report_eq]
  split
  · rename_i valid
    obtain ⟨v,hv⟩ := (ParityBasis.consistent_iff ..).mp valid
    exact (fiber_card _ _ v hv).symm
  · rename_i bad
    have empty : IsEmpty (Fiber (lhs es) (rhs es).get) :=
      ⟨fun x=>bad ((ParityBasis.consistent_iff ..).mpr ⟨x.val,x.property⟩)⟩
    exact Fintype.card_eq_zero.symm

open private prepare_bound from PhysicalPnp.ClauseLocalAffineWork

def bound (n e : ℕ) :=
  (n*(n+2)+6)*e+ClauseLocalAffineWork.pivotBound n e+5*e^2+5*e+2*n+9

theorem report_work (es : List (Equation n)) : (report es).work≤bound n es.length := by
  let d := ParityBasis.Dense.report (lhs es)
  have eq : (lhs es).length=es.length := List.length_map ..
  have piv : ClauseLocalAffineWork.pivotUnits d≤ClauseLocalAffineWork.pivotBound n es.length := by
    apply LE.le.trans_eq _ (congrArg (ClauseLocalAffineWork.pivotBound n) eq)
    obtain ⟨reads,xors,entries⟩ := ParityBasis.Dense.report_cost (lhs es)
    unfold ClauseLocalAffineWork.pivotUnits ClauseLocalAffineWork.pivotBound
    gcongr
  have syn := (ParityBasis.Dense.run_work d.plan (rhs es)).trans_eq (congrArg (fun t=>5*t^2) eq)
  have prep := prepare_bound es
  change ClauseLocalAffineWork.prepare n es+ClauseLocalAffineWork.pivotUnits d+
    (ParityBasis.Dense.run d.plan (rhs es)).work+5*es.length+2*n+9≤_
  dsimp only at syn
  unfold bound; omega

end PhysicalPnp.ClauseFrontierFlatCount.Rank
