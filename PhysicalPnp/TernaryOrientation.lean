import PhysicalPnp.TernaryGridProduct
import Mathlib.Algebra.MvPolynomial.Eval

/-! The outdegree coefficient of a graph polynomial is the signed count
of Eulerian edge subsets (Alon and Tarsi, *Colorings and orientations of
graphs*, Combinatorica 12 (1992), Corollary 2.3, doi:10.1007/BF01204715).
Here each factor is source minus destination, fixing the overall sign. -/
namespace PhysicalPnp.TernaryOrientation

universe u v

structure Graph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

noncomputable section

variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] [DecidableEq E]

def census (f : E → V) (S : Finset E) : V →₀ ℕ := ∑ e ∈ S,Finsupp.single (f e) 1

def outdegree (G : Graph V E) := census G.src Finset.univ

def exponent (G : Graph V E) (S : Finset E) := census G.dst S + census G.src Sᶜ

def Balanced (G : Graph V E) (S : Finset E) := census G.dst S = census G.src S

instance (G : Graph V E) (S : Finset E) : Decidable (Balanced G S) :=
  inferInstanceAs (Decidable (_ = _))

omit [Fintype E] [DecidableEq E] in
theorem census_apply (f : E → V) (S : Finset E) (v : V) :
    census f S v = ∑e ∈ S,if f e=v then 1 else 0 := by
  simp [census,Finsupp.finset_sum_apply,Finsupp.single_apply]

omit [DecidableEq V] in
theorem exponent_eq (G : Graph V E) (S : Finset E) : exponent G S=outdegree G ↔ Balanced G S := by
  have split : census G.src S + census G.src Sᶜ = outdegree G :=
    Finset.sum_add_sum_compl S _
  rw [←split]; exact add_left_inj (census G.src Sᶜ)

variable (R : Type*) [CommRing R]

open MvPolynomial

def polynomial (G : Graph V E) : MvPolynomial V R := ∏ e,(X (G.src e) - X (G.dst e))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem prod_X (f : E → V) (S : Finset E) :
    (∏ e ∈ S,X (f e) : MvPolynomial V R) = monomial (census f S) 1 :=
  (monomial_sum_one S _).symm

omit [DecidableEq V] in
theorem expansion (G : Graph V E) : polynomial R G =
    ∑ S : Finset E,monomial (exponent G S) ((-1:R)^S.card) := by
  unfold polynomial
  simp_rw [sub_eq_neg_add]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_neg,prod_X,prod_X]
  have constant : (-1:MvPolynomial V R)^S.card=C ((-1:R)^S.card) := by simp
  rw [constant,mul_assoc,monomial_mul,one_mul,C_mul_monomial,mul_one]
  rfl

/-- The empty Eulerian subset contributes one, and each selected edge
contributes a minus sign. Repeated edges and loops keep their own indices. -/
theorem coefficient (G : Graph V E) : coeff (outdegree G) (polynomial R G) =
    ∑ S : Finset E, if Balanced G S then (-1:R)^S.card else 0 := by
  rw [expansion,coeff_sum]
  simp only [coeff_monomial,exponent_eq]

variable [Fintype V]

omit [Fintype E] [DecidableEq E] in
theorem census_size (f : E → V) (S : Finset E) : ∑ v, census f S v = S.card := by
  simp_rw [census_apply]
  rw [Finset.sum_comm]
  simp

theorem exponent_size (G : Graph V E) (S : Finset E) : ∑ v, exponent G S v=Fintype.card E := by
  simp only [exponent,Finsupp.add_apply,Finset.sum_add_distrib,census_size]
  exact Finset.card_add_card_compl _

variable {R}

omit [Fintype E] [DecidableEq E] in
/-- Balance preserves every sum of vertex heights on the selected edges. -/
theorem balance_potential (G : Graph V E) (S : Finset E) (balanced : Balanced G S) (h : V → ℕ) :
    ∑e ∈ S,h (G.dst e) = ∑e ∈ S,h (G.src e) := by
  have transport (f : E → V) : ∑ v,h v*census f S v = ∑e ∈ S,h (f e) := by
    simp_rw [census_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  rw [←transport,←transport]
  exact congrArg (fun z : V →₀ ℕ => ∑v,h v*z v) balanced

omit [Fintype E] [DecidableEq E] in
theorem level_on_balanced (G : Graph V E) (h : V → ℕ) (forward : ∀ e,h (G.src e) ≤ h (G.dst e))
    (S : Finset E) (balanced : Balanced G S) (e : E) (mem : e∈S) : h (G.src e)=h (G.dst e) := by
  apply le_antisymm (forward e)
  by_contra! lt
  exact (Finset.sum_lt_sum (fun i _ => forward i) ⟨e,mem,lt⟩).ne (balance_potential G S balanced h).symm

end
end PhysicalPnp.TernaryOrientation
