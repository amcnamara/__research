import PhysicalPnp.WarmPatchElimination
import Mathlib.Tactic

/-! Expand the actual wire-eliminated patch partition function in its
signed cable interactions. An independent global flip of each individual
patch eliminates every coefficient with odd incidence at that patch. -/
namespace PhysicalPnp.WarmGaugeCycles

open IsingPatchNetwork (Cable Patches terminal)
open WarmPatchElimination (z baseWeight reference attenuation factor)
set_option synthInstance.maxSize 2048

def spinSign (b : Bool) : ℚ := if b then -1 else 1
private theorem spin_not (b : Bool) : spinSign (!b) = -spinSign b := by cases b <;> norm_num [spinSign]

def edgeSign (neg : Cable N→Bool) (a : Patches N) (e : Cable N) :=
  spinSign (neg e)*spinSign (terminal a e false)*spinSign (terminal a e true)

theorem factor_eq (neg : Cable N→Bool) (a : Patches N) (e : Cable N) :
    factor neg a e=1+edgeSign neg a e*attenuation e := by
  cases hn : neg e <;> cases hl : terminal a e false <;> cases hr : terminal a e true <;>
    simp [factor,WarmPatchElimination.right,edgeSign,spinSign,hn,hl,hr,sub_eq_add_neg]

theorem abs_edgeSign (neg : Cable N→Bool) (a : Patches N) (e : Cable N) : |edgeSign neg a e|=1 := by
  have h (b : Bool) : |spinSign b|=1 := by cases b <;> norm_num [spinSign]
  simp only [edgeSign,abs_mul,h,one_mul]

def coefficient (neg : Cable N→Bool) (S : Finset (Cable N)) :=
  ∑a : Patches N,baseWeight a*∏e∈S,edgeSign neg a e
def monomial (S : Finset (Cable N)) := ∏e∈S,attenuation e

theorem expansion (neg : Cable N→Bool) :
    Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z = ∑S : Finset (Cable N),coefficient neg S*monomial S := by
  rw [WarmPatchElimination.partition]
  simp_rw [factor_eq,Finset.prod_one_add,Finset.powerset_univ,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [coefficient,monomial,Finset.prod_mul_distrib,Finset.sum_mul,mul_assoc]

/-- Flip every spin of one square patch, at all its actual lattice sites. -/
def flip (i : Fin N) : Patches N ≃ Patches N where
  toFun a j r c := if j=i then !(a j r c) else a j r c
  invFun a j r c := if j=i then !(a j r c) else a j r c
  left_inv a := by funext j r c; by_cases h : j=i <;> simp [h]
  right_inv a := by funext j r c; by_cases h : j=i <;> simp [h]

private theorem internal (p : IsingConsensus.Patch k) : IsingConsensus.energy (fun r c=> !(p r c))=IsingConsensus.energy p := by
  have same (a b : Bool) : HotChain.mismatch (!a) (!b)=HotChain.mismatch a b := by cases a <;> cases b <;> rfl
  simp only [IsingConsensus.energy,IsingConsensus.line,same]

theorem base_invariant (i : Fin N) (a : Patches N) : baseWeight (flip i a)=baseWeight a := by
  have same (j : Fin N) : IsingConsensus.energy (flip i a j)=IsingConsensus.energy (a j) := by
    by_cases h : j=i <;> simp [flip,h,internal]
  simp only [baseWeight,WarmPatchElimination.patchWeight,same]

def touches (i : Fin N) (e : Cable N) := e.1.val.1=i ∨ e.1.val.2=i

instance (i : Fin N) (e : Cable N) : Decidable (touches i e) := inferInstanceAs (Decidable (_ ∨ _))

def incidence (i : Fin N) (S : Finset (Cable N)) := (S.filter (touches i)).card

private theorem edge_flip (neg : Cable N→Bool) (i : Fin N) (a : Patches N) (e : Cable N) :
    edgeSign neg (flip i a) e=(if touches i e then -1 else 1)*edgeSign neg a e := by
  by_cases l : e.1.val.1=i
  · have r : e.1.val.2≠i := fun h=>e.1.property.ne (l.trans h.symm)
    simp [edgeSign,flip,terminal,touches,l,r,spin_not]
  · by_cases r : e.1.val.2=i <;> simp [edgeSign,flip,terminal,touches,l,r,spin_not]

private theorem mult (i : Fin N) (S : Finset (Cable N)) :
    (∏e∈S, if touches i e then (-1:ℚ) else 1)=(-1)^incidence i S := by
  rw [Finset.prod_ite]
  simp [incidence]

theorem parity (neg : Cable N→Bool) (S : Finset (Cable N)) (i : Fin N) :
    coefficient neg S=(-1:ℚ)^incidence i S*coefficient neg S := by
  have perm := (flip i).sum_comp (fun a=>baseWeight a*∏e∈S,edgeSign neg a e)
  change _=coefficient neg S at perm
  calc
    coefficient neg S = ∑a : Patches N,baseWeight (flip i a)*∏e∈S,edgeSign neg (flip i a) e := perm.symm
    _ = _ := by
      simp only [base_invariant,edge_flip,Finset.prod_mul_distrib,mult,coefficient,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _=>by ring)

theorem odd_zero (neg : Cable N→Bool) (S : Finset (Cable N)) (i : Fin N) (h : Odd (incidence i S)) :
    coefficient neg S=0 := by
  have eq := parity neg S i
  rw [h.neg_one_pow] at eq
  linarith

/-- Only even-degree cable subgraphs contribute. Different parallel cables
between one unordered pair count as distinct edges of a two-edge cycle. -/
theorem even_expansion (neg : Cable N→Bool) :
    Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z =
      ∑S : Finset (Cable N),if ∀i,Even (incidence i S) then coefficient neg S*monomial S else 0 := by
  rw [expansion]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs with h
  · rfl
  · obtain ⟨i,odd⟩ := not_forall.mp h
    rw [odd_zero neg S i (Nat.not_even_iff_odd.mp odd),zero_mul]

theorem singleton_zero (neg : Cable N→Bool) (e : Cable N) : coefficient neg {e}=0 := by
  apply odd_zero neg _ e.1.val.1
  have hit : touches e.1.val.1 e := Or.inl rfl
  simp [incidence,Finset.filter_singleton,hit]

end PhysicalPnp.WarmGaugeCycles
