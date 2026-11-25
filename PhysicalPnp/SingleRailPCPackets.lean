import PhysicalPnp.SingleRailPCGates

/-! A linear row and the Boolean equations of its three wires derive all
four CNF clauses printed by the physical junction. The coefficient two is
invertible in the field of three elements. -/
namespace PhysicalPnp.SingleRailPC

open TernaryGridPC MvPolynomial
open TernaryGridPC.Files (ClauseAxiom falseTerm falseProduct)
open SharingCircle (Triple)
open Std.Sat (CNF)

theorem false_degree (c : CNF.Clause I) : (falseProduct c).totalDegree ≤ c.length := by
  induction c with
  | nil => simp [falseProduct]
  | cons l c ih =>
    change (falseTerm l * falseProduct c).totalDegree ≤ c.length+1
    have literal : (falseTerm l).totalDegree ≤ 1 := by
      cases sign : l.2
      · simp [falseTerm,sign]
      · exact (by simpa only [falseTerm,sign,if_true] using
          ((totalDegree_sub (1:Poly I) (X l.1)).trans (by simp : _ ≤ 1)))
    exact (totalDegree_mul ..).trans (by omega)

theorem source_bit (G : CNF I) (i : I) : Derives (ClauseAxiom G) 9 (X i^2-X i) :=
  .initial (.boolean i) ((totalDegree_sub ..).trans (by simp))

theorem source_zero (G : CNF ℕ) : Derives (ClauseAxiom G) 9 0 := by
  simpa using (source_bit G 0).scale 0

theorem source_defect (G : CNF ℕ) (small : ∀c∈G,c.length≤3)
    (p : Poly ℕ) (ok : Allowed G p) : Derives (ClauseAxiom G) 9 p := by
  rcases ok with rfl|⟨c,hc,rfl⟩
  · exact source_zero G
  · have enough := (false_degree c).trans ((small c hc).trans (by decide : 3≤9))
    simpa using (source_zero G).sub (.initial (.clause hc) enough)

private theorem three_zero : (3 : Poly I)=0 := by
  have h : (3:Scalar)=0 := by decide
  simpa only [map_ofNat,map_zero] using congrArg (C : Scalar→+*Poly I) h

private theorem pairs (a b c : Wire I) {A : Poly I→Prop}
    (a3 : a.width≤3) (b3 : b.width≤3) (c3 : c.width≤3)
    (ba : Derives A 9 (a.val^2-a.val)) (bb : Derives A 9 (b.val^2-b.val))
    (bc : Derives A 9 (c.val^2-c.val)) (sum_ : Derives A 9 (a.val+b.val+c.val-1)) :
    Derives A 9 (a.val*b.val) ∧ Derives A 9 (a.val*c.val) ∧ Derives A 9 (b.val*c.val) := by
  let x:=a.val
  let y:=b.val
  let z:=c.val
  have deg : (x+y+z-1).totalDegree ≤ 3 := by
    apply (totalDegree_sub ..).trans (max_le _ (by simp))
    apply (totalDegree_add ..).trans (max_le _ (c.degree.trans c3))
    exact (totalDegree_add ..).trans (max_le (a.degree.trans a3) (b.degree.trans b3))
  have ha : Derives A 9 (x*y+x*z) := by
    convert (a.times sum_ (by change (x+y+z-1).totalDegree+_ ≤ 9; omega)).sub ba using 1
    change x*y+x*z=x*(x+y+z-1)-(x^2-x); ring
  have hb : Derives A 9 (x*y+y*z) := by
    convert (b.times sum_ (by change (x+y+z-1).totalDegree+_ ≤ 9; omega)).sub bb using 1
    change x*y+y*z=y*(x+y+z-1)-(y^2-y); ring
  have hc : Derives A 9 (x*z+y*z) := by
    convert (c.times sum_ (by change (x+y+z-1).totalDegree+_ ≤ 9; omega)).sub bc using 1
    change x*z+y*z=z*(x+y+z-1)-(z^2-z); ring
  have xy : Derives A 9 (x*y) := by
    have identity : x*y = (x*z+y*z) - ((x*y+x*z)+(x*y+y*z)) + 3*(x*y) := by ring
    rw [identity, three_zero, zero_mul, add_zero]
    exact hc.sub (ha.add hb)
  exact ⟨xy,by simpa only [add_sub_cancel_left] using ha.sub xy,
    by simpa only [add_sub_cancel_left] using hb.sub xy⟩

theorem packet_line (g : V→Wire I) (r : Triple V) (c : CNF.Clause V) (here : c∈r.rows)
    {A : Poly I→Prop} (zero : Derives A 9 0) (bits : ∀i,Derives A 9 (X i^2-X i))
    (width : ∀v,(g v).width≤3) (sum_ : Derives A 9 (defect (fun v=>(g v).val) r)) :
    Derives A 9 (aeval (fun v=>(g v).val) (falseProduct c)) := by
  let a:=g r.a
  let b:=g r.b
  let t:=g r.c
  have boolean (v) := (g v).boolean zero bits (by have := width v; omega)
  obtain ⟨ab,at_,bt⟩ := pairs a b t (width _) (width _) (width _) (boolean _) (boolean _) (boolean _) sum_
  simp only [Triple.rows,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl|rfl|rfl|rfl
  · have bound := (totalDegree_mul b.val t.val).trans (Nat.add_le_add b.degree t.degree)
    have triple := a.times bt (by have ha:=width r.a; have hb:=width r.b; have ht:=width r.c
                                  change (b.val*t.val).totalDegree+a.width ≤ 9
                                  change a.width≤3 at ha; change b.width≤3 at hb; change t.width≤3 at ht
                                  omega)
    have clause := ((((zero.sub sum_).add ab).add at_).add bt).sub triple
    convert clause using 1
    simp only [falseProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,falseTerm,
      if_true,map_mul,map_one,map_sub,aeval_X,mul_one,zero_sub,defect]
    change (1-a.val)*((1-b.val)*(1-t.val)) =
      -(a.val+b.val+t.val-1)+a.val*b.val+a.val*t.val+b.val*t.val-a.val*(b.val*t.val)
    ring
  · simpa [falseProduct,falseTerm,a,b] using ab
  · simpa [falseProduct,falseTerm,b,t] using bt
  · simpa [falseProduct,falseTerm,a,t] using at_

end PhysicalPnp.SingleRailPC
