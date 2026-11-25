import PhysicalPnp.TernaryGridPCClauses

/-! Boolean wire expressions for bounded-degree substitutions in polynomial
calculus over the three-element field. A product counts both input degrees.
Complementation preserves the degree bound. -/
namespace PhysicalPnp.SingleRailPC

open MvPolynomial TernaryGridPC

inductive Wire (V : Type*)
  | bit (value : Bool)
  | site (v : V)
  | inv (a : Wire V)
  | prod (a b : Wire V)

namespace Wire

def width : Wire V → ℕ
  | .bit _ => 0
  | .site _ => 1
  | .inv a => a.width
  | .prod a b => a.width + b.width

noncomputable def val : Wire V → Poly V
  | .bit b => if b then 1 else 0
  | .site v => X v
  | .inv a => 1-a.val
  | .prod a b => a.val*b.val

theorem degree (w : Wire V) : w.val.totalDegree ≤ w.width := by
  induction w with
  | bit b => cases b <;> simp [val,width]
  | site v => simp [val,width]
  | inv a ih => exact (totalDegree_sub ..).trans (max_le (by simp) ih)
  | prod a b ha hb => exact (totalDegree_mul ..).trans (Nat.add_le_add ha hb)

/-- Multiply a proved equation by this expression using only the ordinary
variable rule, addition, and scalar multiplication, all at the stated cap. -/
theorem times (w : Wire V) {A : Poly V → Prop} {p : Poly V} {D : ℕ}
    (line : Derives A D p) (room : p.totalDegree+w.width ≤ D) :
    Derives A D (w.val*p) := by
  induction w generalizing p with
  | bit b =>
    cases b
    · simpa [val] using line.scale 0
    · simpa [val] using line
  | site v =>
    exact .variableMul v line ((totalDegree_mul ..).trans (by simpa [width, Nat.add_comm] using room))
  | inv w ih =>
    simpa [val, sub_mul] using line.sub (ih line room)
  | prod a b ha hb =>
    change p.totalDegree+(a.width+b.width) ≤ D at room
    have first := hb line (by omega)
    have bound := (totalDegree_mul b.val p).trans (Nat.add_le_add_right b.degree _)
    simpa [val, mul_assoc] using ha first (by omega)

private theorem square_degree (a : Wire V) : (a.val^2-a.val).totalDegree ≤ 2*a.width := by
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ a.degree)) (by have := a.degree; omega)

theorem boolean (w : Wire V) {A : Poly V → Prop} {D : ℕ} (zero : Derives A D 0)
    (siteLines : ∀v, Derives A D (X v^2-X v)) (room : 2*w.width ≤ D) :
    Derives A D (w.val^2-w.val) := by
  induction w with
  | bit b => cases b <;> simpa [val] using zero
  | site v => exact siteLines v
  | inv a ha =>
    convert ha room using 1
    change (1-a.val)^2-(1-a.val)=a.val^2-a.val
    ring
  | prod a b ha hb =>
    change 2*(a.width+b.width) ≤ D at room
    have ba := ha (by omega)
    have bb := hb (by omega)
    have ra := square_degree a
    have rb := square_degree b
    have t := (Wire.prod b b).times ba (by change _ + (b.width+b.width) ≤ D; omega)
    have u := a.times bb (by omega)
    convert t.add u using 1
    change (a.val*b.val)^2-a.val*b.val=(b.val*b.val)*(a.val^2-a.val)+a.val*(b.val^2-b.val)
    ring

end Wire

theorem degree_substitute (g : I → Poly V) (k : ℕ) (bounded : ∀i,(g i).totalDegree ≤ k)
    (p : Poly I) : (aeval g p).totalDegree ≤ k*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  apply (totalDegree_mul ..).trans
  change (C _ : Poly V).totalDegree + (∏ i ∈ m.support, g i ^ m i).totalDegree ≤ _
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod ..).trans
  apply le_trans _ (Nat.mul_le_mul_left k (le_totalDegree hm))
  rw [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) (bounded i))

theorem simulate {A : Poly I → Prop} {B : Poly V → Prop} (g : I → Wire V) (k station : ℕ)
    (width : ∀i,(g i).width ≤ k)
    (inputs : ∀ p, A p → Derives B station (aeval (fun i=>(g i).val) p))
    {p d} (proof : Derives A d p) :
    Derives B (max station (k*d)) (aeval (fun i=>(g i).val) p) := by
  induction proof with
  | initial given _ => exact (inputs _ given).weaken (le_max_left ..)
  | add _ _ hp hq => simpa using hp.add hq
  | scale a _ hp => simpa using hp.scale a
  | @variableMul i p _ cap hp =>
    by_cases z : p=0
    · subst p; simpa using hp
    · have before := degree_substitute (fun i=>(g i).val) k (fun j=>(g j).degree.trans (width j)) p
      have space := Nat.mul_le_mul_left k (degree_variableMul i p z ▸ cap)
      rw [Nat.mul_add, Nat.mul_one] at space
      simpa using (g i).times hp ((Nat.add_le_add before (width i)).trans
        (by omega : k*p.totalDegree+k ≤ max station (k*d)))

end PhysicalPnp.SingleRailPC
