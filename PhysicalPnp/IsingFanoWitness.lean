import PhysicalPnp.IsingFano

/-! Local four-sign null relations and equality across shared Fano points.
The 28 homogeneous tests cannot all vanish on an assignment of actual binary spins. -/

namespace PhysicalPnp.IsingFanoWitness

open IsingFano (Point Line Reading point hadamard coeff localSum extract)
open QuadraticPhase (sign)
open IsingParityWitness (signed)

def representative : Point → Line × Fin 3 := ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2)]

theorem incident : ∀ p : Point, point (representative p).1 (representative p).2=p := by decide

abbrev Test := Line ⊕ Line × Fin 3

def atLine (l : Line) (h : Fin 4 → ℤ) (s : Reading) := if s.1=l then h s.2 else 0

def extractCharge (l : Line) (j : Fin 3) := atLine l (fun k => hadamard k j)

def charge : Test → Reading → ℤ
  | .inl l => atLine l (fun _ => 1)
  | .inr (l,j) => fun s =>
    let r := representative (point l j)
    extractCharge l j s-extractCharge r.1 r.2 s

def dot (c x : Reading → ℤ) := ∑ s,c s*x s

private theorem dot_atLine (l : Line) (h : Fin 4→ℤ) (x : Reading→ℤ) :
    dot (atLine l h) x = ∑ k, h k*x (l,k) := by
  rw [dot,Fintype.sum_prod_type]
  simp only [atLine,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem line_test (x : Reading→ℤ) (l : Line) : dot (charge (.inl l)) x=localSum x l := by
  rw [charge,dot_atLine]; simp [localSum]

theorem point_test (x : Reading→ℤ) (l : Line) (j : Fin 3) :
    dot (charge (.inr (l,j))) x = extract x l j -
      extract x (representative (point l j)).1 (representative (point l j)).2 := by
  unfold dot charge
  simp only [sub_mul,Finset.sum_sub_distrib]
  change dot (extractCharge l j) x - dot (extractCharge _ _) x=_
  rw [extractCharge,extractCharge,dot_atLine,dot_atLine]; rfl

/-- Every test vector used by the energy has zero squared length in the
candidate Gram matrix because its seven projected integer coefficients all vanish. -/
theorem projected_zero (w : Test) (p : Point) : dot (charge w) (fun s => coeff s p)=0 := by
  rcases w with l|⟨l,j⟩
  · rw [line_test,IsingFano.sum_coeff]
  · rw [point_test,IsingFano.extract_coeff,IsingFano.extract_coeff,incident,sub_self]

/-- Two plus signs and two minus signs in a four-row block pick precisely
one of the three Hadamard columns, up to reversing all four signs. -/
private theorem one_per_line : ∀ v : Fin 4 → Bool, (∑ k, sign (v k))=0 →
    (∑ j : Fin 3, if (∑ k : Fin 4, hadamard k j*sign (v k))=0 then (0:ℤ) else 1)=1 := by
  decide +kernel

private theorem incidence_count (f : Point → ℤ) :
    (∑ l : Line, ∑ j : Fin 3,f (point l j))=3*∑ p, f p := by
  simp [Fin.sum_univ_succ,point]
  ring

theorem no_zero (x : Reading → Bool) : ¬ ∀ w, signed (charge w) x=0 := by
  intro h
  let y := fun s => sign (x s)
  let selected := fun p : Point => if extract y (representative p).1 (representative p).2=0 then (0:ℤ) else 1
  have all (w : Test) : dot (charge w) y=0 := h w
  have one (l : Line) : (∑ j,selected (point l j))=1 := by
    have sum := (line_test y l).symm.trans (all (.inl l))
    have agree (j : Fin 3) : selected (point l j) = if extract y l j=0 then (0:ℤ) else 1 := by
      have eq := sub_eq_zero.mp ((point_test y l j).symm.trans (all (.inr (l,j))))
      simp [selected,eq]
    simp only [agree]
    exact one_per_line (fun k => x (l,k)) sum
  have double := incidence_count selected
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at double
  omega

def energy (x : Reading → Bool) : ℤ := ∑ w : Test,(signed (charge w) x)^2

theorem positive (x : Reading→Bool) : 1≤energy x := by
  obtain ⟨w,hw⟩ := Classical.not_forall.mp (no_zero x)
  have pos : 0<(signed (charge w) x)^2 := sq_pos_of_ne_zero hw
  have bound : (signed (charge w) x)^2≤energy x :=
    Finset.single_le_sum (f:=fun w : Test => (signed (charge w) x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
  omega

private def oddBlock (a : Fin 4→Bool) := xor (xor (a 0) (a 1)) (xor (a 2) (a 3))
private def total (a : Fin 4→Bool) := ∑ k, sign (a k)
private def column (a : Fin 4→Bool) (j : Fin 3) := ∑ k, hadamard k j*sign (a k)

private theorem block_bounds : ∀ a : Fin 4→Bool,
    (if oddBlock a then (4:ℤ) else 0)≤(total a)^2 ∧
    (oddBlock a=false → total a≠0 → 16≤(total a)^2) := by decide +kernel

private theorem link_bounds : ∀ (a b : Fin 4→Bool) (i j : Fin 3),
    (if oddBlock a=oddBlock b then (0:ℤ) else 4)≤(column a i-column b j)^2 ∧
    (oddBlock a=false → oddBlock b=false → column a i≠column b j → 16≤(column a i-column b j)^2) := by
  decide +kernel

private def defects (flag : Line→Bool) : Test→ℤ
  | .inl l => if flag l then 1 else 0
  | .inr (l,j) => if flag l=flag (representative (point l j)).1 then 0 else 1

private theorem four_defects : ∀ f : Line→Bool, (∃ l,f l=true) → 4≤∑ w : Test,defects f w := by
  decide +kernel

/-- Any line with an odd number of minus signs costs at least four, as does any
disagreement in that parity across shared points. If all lines are even, every
nonzero local or shared-point residual already costs at least sixteen. -/
theorem ground_lower (x : Reading→Bool) : 16≤energy x := by
  let v := fun l k => x (l,k)
  let f := fun l => oddBlock (v l)
  have line (l : Line) : signed (charge (.inl l)) x=total (v l) := line_test _ l
  have link (l : Line) (j : Fin 3) : signed (charge (.inr (l,j))) x =
      column (v l) j-column (v (representative (point l j)).1) (representative (point l j)).2 := point_test _ l j
  by_cases any : ∃ l,f l=true
  · have charge_le (w : Test) : 4*defects f w≤(signed (charge w) x)^2 := by
      rcases w with l|⟨l,j⟩
      · rw [line]
        simpa only [defects,f,mul_ite,mul_one,mul_zero] using (block_bounds (v l)).1
      · rw [link]
        simpa only [defects,f,mul_ite,mul_one,mul_zero] using (link_bounds (v l) _ j _).1
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => charge_le w)
    rw [← Finset.mul_sum] at bound
    have four := four_defects f any
    change _≤∑ w,(signed (charge w) x)^2
    omega
  · have even (l : Line) : oddBlock (v l)=false := Bool.eq_false_of_not_eq_true (fun h => any ⟨l,h⟩)
    obtain ⟨w,h⟩ := Classical.not_forall.mp (no_zero x)
    have big : 16≤(signed (charge w) x)^2 := by
      rcases w with l|⟨l,j⟩
      · rw [line] at h ⊢; exact (block_bounds _).2 (even _) h
      · rw [link] at h ⊢; exact (link_bounds _ _ _ _).2 (even _) (even _) (sub_ne_zero.mp h)
    exact big.trans (Finset.single_le_sum (f:=fun w : Test => (signed (charge w) x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ w))

def exampleSpin (s : Reading) := (![
  ![false,true,false,true], ![false,true,false,true], ![false,true,false,true],
  ![false,true,true,true], ![false,false,true,true], ![false,true,false,true], ![false,true,true,false]] : Line→Fin 4→Bool) s.1 s.2

theorem ground_attained : energy exampleSpin=16 := by decide +kernel

end PhysicalPnp.IsingFanoWitness
