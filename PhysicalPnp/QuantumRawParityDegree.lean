import PhysicalPnp.ClauseOverlapLadderChain
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A degree-d function on the Boolean cube is represented here as a sum
of terms that each depend on at most d coordinates. This is the multilinear
polynomial representation on a Boolean cube, allowing vector coefficients.
The top parity cancels against every such term when d is smaller than the
number of input signs. See Beals, Buhrman, Cleve, Mosca and de Wolf,
*Quantum lower bounds by polynomials*, https://arxiv.org/abs/quant-ph/9802049. -/
namespace PhysicalPnp.QuantumRawParity
abbrev Bits (m : ℕ) := Fin m→Bool
open ClauseOverlapLadder (total toggle total_toggle)

def Depends (s : Finset (Fin m)) (f : Bits m→E) := ∀x y,(∀i∈s,x i=y i) → f x=f y

inductive Degree {m : ℕ} {E : Type*} [Add E] (d : ℕ) : (Bits m→E)→Prop where
  | piece {f : Bits m→E} (s : Finset (Fin m)) (small : s.card≤d) (onSites : Depends s f) : Degree d f
  | add {f g : Bits m→E} (first : Degree d f) (second : Degree d g) : Degree d (fun x=>f x+g x)

theorem Degree.constant [Add E] (d : ℕ) (c : E) : Degree (m:=m) d (fun _=>c) :=
  .piece ∅ (by simp) (fun _ _ _=>rfl)

theorem Degree.map [Add E] [Add H] {f : Bits m→E} (h : Degree d f) (g : E→H)
    (linear : ∀u v,g (u+v)=g u+g v) : Degree d (fun x=>g (f x)) := by
  induction h with
  | piece s dim stable => exact .piece s dim (fun x y same=>congrArg g (stable x y same))
  | add _ _ ih jh => simpa only [linear] using ih.add jh

theorem Degree.sum [AddCommMonoid E] (s : Finset I) (f : I→Bits m→E)
    (h : ∀i∈s,Degree d (f i)) : Degree d (fun x=>∑i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Degree.constant (m:=m) d (0:E))
  | @insert i s absent ih =>
    simpa only [Finset.sum_insert absent] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j mem=>h j (Finset.mem_insert_of_mem mem)))

theorem Degree.combine [Add E] [Add H] [Add K] {f : Bits m→E} {g : Bits m→H}
    (left : Degree d f) (right : Degree e g) (b : E→H→K)
    (addLeft : ∀u v z,b (u+v) z=b u z+b v z) (addRight : ∀u v z,b u (v+z)=b u v+b u z) :
    Degree (d+e) (fun x=>b (f x) (g x)) := by
  induction left with
  | @piece f s small stable =>
    induction right with
    | piece t few fixed =>
      exact .piece (s∪t) ((Finset.card_union_le ..).trans (Nat.add_le_add small few))
        (fun x y h=>by rw [stable x y (fun i hi=>h i (Finset.mem_union_left _ hi)),
          fixed x y (fun i hi=>h i (Finset.mem_union_right _ hi))])
    | add _ _ ih jh => simpa only [addRight] using ih.add jh
  | add _ _ ih jh => simpa only [addLeft] using ih.add jh

/-- A single address can control any additive operation, provided its
physical input bit depends on at most one of the independent signs. -/
theorem Degree.control [Add E] [Add H] {f : Bits m→E} (input : Degree d f) (read : Bits m→Bool)
    (s : Finset (Fin m)) (small : s.card≤1) (stable : Depends s read) (g : Bool→E→H)
    (add : ∀b u v,g b (u+v)=g b u+g b v) : Degree (d+1) (fun x=>g (read x) (f x)) := by
  induction input with
  | piece t few fixed =>
    exact .piece (t∪s) ((Finset.card_union_le ..).trans (Nat.add_le_add few small))
      (fun x y h=>by rw [stable x y (fun i hi=>h i (Finset.mem_union_right _ hi)),
        fixed x y (fun i hi=>h i (Finset.mem_union_left _ hi))])
  | add _ _ ih jh => simpa only [add] using ih.add jh

private def toggling (i : Fin m) : Equiv.Perm (Bits m) :=
  ⟨(toggle · i),(toggle · i),by intro x; funext j; by_cases h : j=i <;> simp [toggle,h],
    by intro x; funext j; by_cases h : j=i <;> simp [toggle,h]⟩

def contrast (f : Bits m→ℝ) := ∑x,if total x then f x else -(f x)

theorem parity_orthogonal {f : Bits m→ℝ} (low : Degree d f) (short : d<m) : contrast f=0 := by
  induction low with
  | @piece f s small stable =>
    have missing : ∃i : Fin m,i∉s := by
      by_contra! full
      have all : s=Finset.univ := Finset.eq_univ_of_forall full
      simp [all] at small
      omega
    obtain ⟨i,absent⟩ := missing
    have unchanged (x : Bits m) : f (toggle x i)=f x := stable _ _ (by
      intro j hj
      have ne : j≠i := fun eq=>absent (eq ▸ hj)
      simp [toggle,ne])
    let row (x : Bits m) := if total x then f x else -(f x)
    have cancel (x : Bits m) : row (toggling i x)= -row x := by
      change (if total (toggle x i) then f (toggle x i) else -f (toggle x i))=_
      rw [total_toggle,unchanged]
      cases h : total x <;> simp [row,h]
    have bij := Equiv.sum_comp (toggling i) row
    simp only [cancel,Finset.sum_neg_distrib] at bij
    change (∑x,row x)=0
    linarith
  | @add f g _ _ ih jh =>
    have split (x : Bits m) : (if total x then f x + g x else -(f x+g x))=
        (if total x then f x else -f x)+(if total x then g x else -g x) := by
      cases h : total x <;> simp [h,add_comm]
    simp only [contrast,split,Finset.sum_add_distrib]
    exact (show contrast f+contrast g=0 by rw [ih,jh,zero_add])

/-- Any common strict gap between even and odd acceptance requires full
degree. The acceptance values themselves need not be bounded by one. -/
theorem parity_degree {f : Bits m→ℝ} (low : Degree d f) (center : ℝ)
    (odd : ∀x,total x=true → center<f x) (even : ∀x,total x=false → f x<center) : m≤d := by
  by_contra! short
  have degree := low.add (Degree.constant d (-center))
  have zero := parity_orthogonal degree short
  have positive : ∀x : Bits m,0<(if total x then f x + -center else -(f x + -center)) := by
    intro x
    cases h : total x
    · have := even x h; simp [h]; linarith
    · have := odd x h; simp [h]; linarith
  have pos := Finset.sum_pos (s:=Finset.univ) (fun x _=>positive x) Finset.univ_nonempty
  change (∑x,if total x then f x + -center else -(f x + -center))=0 at zero
  linarith

end PhysicalPnp.QuantumRawParity
