import PhysicalPnp.TernaryOrientationCertificate
import PhysicalPnp.TernaryGridGraph

/-! Check every unordered edge of the graph obtained from the original
SAT word. The numbering equivalences and cycle chart are supplied. The
compiler's raw soundness also covers malformed inputs. -/
namespace PhysicalPnp.TernaryOrientation

variable {B J V E : Type*}

/-- The indices in the file retain parallel records (and any loops). -/
def rowGraph (rows : List (Fin n × Fin n)) : Graph (Fin n) (Fin rows.length) :=
  ⟨fun i => (rows.get i).1,fun i => (rows.get i).2⟩

def flipped [DecidableEq E] (G : Graph V E) (S : Finset E) : Graph V E :=
  ⟨fun e => if e∈S then G.dst e else G.src e,fun e => if e∈S then G.src e else G.dst e⟩

/-- Reorienting an arbitrary set of edge records changes only the global
sign, including when the polynomial has other nonzero coefficients. -/
theorem flipped_polynomial (R : Type*) [CommRing R] [Fintype E] [DecidableEq E] (G : Graph V E) (S : Finset E) :
    polynomial R (flipped G S)=MvPolynomial.C ((-1:R)^S.card)*polynomial R G := by
  open MvPolynomial in
  have factor (e : E) : (X ((flipped G S).src e)-X ((flipped G S).dst e) : MvPolynomial V R)=
      (if e∈S then -1 else 1)*(X (G.src e)-X (G.dst e)) := by
    by_cases h : e∈S <;> simp [flipped,h,neg_sub]
  simp only [polynomial,factor,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite]
  simp

theorem flipped_coefficient (R : Type*) [CommRing R] [Fintype E] [DecidableEq E] (G : Graph V E) (S : Finset E)
    (k : V →₀ ℕ) : MvPolynomial.coeff k (polynomial R (flipped G S))=(-1:R)^S.card*MvPolynomial.coeff k (polynomial R G) := by
  rw [flipped_polynomial,MvPolynomial.coeff_C_mul]

theorem rows_iff (rows : List (Fin n × Fin n)) (x : Fin n → TernaryGridPolynomial.Scalar) :
    Proper (rowGraph rows) x ↔ IncidenceBag.Color.SAT.Proper rows x := by
  constructor
  · intro h e mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact h i
  · intro h i; exact h _ (List.get_mem rows i)

namespace Cycles

variable [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]

def samePair [DecidableEq V] (u v a b : V) : Bool := decide ((u=a ∧ v=b) ∨ (u=b ∧ v=a))

def checkPairs {len : B → ℕ} [DecidableEq V] (vertices : Vertex len ≃ V) (edges : Edge len J ≃ E)
    (bridge : Graph (Vertex len) J) (G : Graph V E) : Bool :=
  decide (∀ e,samePair (G.src (edges e)) (G.dst (edges e)) (vertices ((graph len bridge).src e))
    (vertices ((graph len bridge).dst e))=true)

theorem unordered {len : B → ℕ} [DecidableEq V] (bridge : Graph (Vertex len) J) (height : B → ℕ)
    (vertices : Vertex len ≃ V) (edges : Edge len J ≃ E) (G : Graph V E) (pass : audit len bridge height=true)
    (record : checkPairs vertices edges bridge G=true) : ∃x,Proper G x := by
  obtain ⟨x,h⟩ := accepted len bridge height pass
  refine ⟨x ∘ vertices.symm,?_⟩
  intro e
  obtain ⟨u,rfl⟩ := edges.surjective e
  simp only [checkPairs,samePair,decide_eq_true_eq] at record
  rcases record u with ⟨src,dst⟩|⟨src,dst⟩
  · simpa [Function.comp_def,src,dst] using h u
  · simpa [Function.comp_def,src,dst] using (h u).symm

open IncidenceBag.Color.SAT (raw)

theorem raw_yes (w : Word) (len : B → ℕ) (bridge : Graph (Vertex len) J) (height : B → ℕ)
    (vertices : Vertex len ≃ Fin (raw w).sites) (edges : Edge len J ≃ Fin (raw w).edges.length)
    (pass : audit len bridge height=true) (record : checkPairs vertices edges bridge (rowGraph (raw w).edges)=true) :
    HistoryCNF.BinarySAT w := by
  obtain ⟨x,h⟩ := unordered bridge height vertices edges _ pass record
  exact (IncidenceBag.Color.SAT.raw_iff w).mp ((IncidenceBag.Color.SAT.all_vertices _).mpr ⟨x,(rows_iff _ x).mp h⟩)

end Cycles
end PhysicalPnp.TernaryOrientation
