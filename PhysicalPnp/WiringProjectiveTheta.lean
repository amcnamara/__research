import PhysicalPnp.WiringSoftGroundPacking
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The conflict graph of the reduced three-port station equations. The real theta
body uses a unit handle, vertex diagonal equal to handle marginal, and zero entries
on edges. Maximizing the sum of marginals gives the unweighted Lovász number in
the exclusivity-graph convention of Cabello, Severini and Winter, *Physical Review
Letters* 112, 040401 (2014), https://doi.org/10.1103/PhysRevLett.112.040401. -/

namespace PhysicalPnp.WiringProjective.Theta

open SharingCircle (Order)
open WiringSoftGround
open Matrix
open scoped Matrix

/-- Two distinct sites conflict precisely when one of the three unordered port
pairs in some reduced station has these endpoints. -/
def graph (e p : Order n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ t : Packing.Pair n,
    Packing.endpoints e p t = (u,v) ∨ Packing.endpoints e p t = (v,u)
  symm := by
    rintro u v ⟨ne,t,h⟩
    exact ⟨Ne.symm ne,t,h.symm⟩
  loopless u h := h.1 rfl

theorem same_row_edge (e p : Order n) (proper : Packing.Proper e p) (t : Packing.Pair n) :
    (graph e p).Adj (Packing.endpoints e p t).1 (Packing.endpoints e p t).2 := by
  refine ⟨?_,t,Or.inl rfl⟩
  obtain ⟨i,j⟩ := t
  fin_cases j
  · exact (proper i).1
  · exact (proper i).2.1
  · exact (proper i).2.2

/-- Boolean single-use codebooks for this conflict graph are exactly the sets
whose selected ports never collide at a station. -/
theorem independent_iff (e p : Order n) (proper : Packing.Proper e p) (S : Finset (Fin n)) :
    (graph e p).IsIndepSet (S : Set (Fin n)) ↔ Packing.Free e p S := by
  constructor
  · intro independent
    apply Finset.eq_empty_of_forall_not_mem
    intro t hit
    obtain ⟨a,b⟩ := (Packing.mem_active e p S t).mp hit
    have edge := same_row_edge e p proper t
    exact independent a b edge.ne edge
  · intro free u hu v hv _ edge
    obtain ⟨_,t,h | h⟩ := edge
    · have hit := (Packing.mem_active e p S t).mpr (by simpa only [h] using And.intro hu hv)
      rw [free] at hit
      exact Finset.not_mem_empty _ hit
    · have hit := (Packing.mem_active e p S t).mpr (by simpa only [h] using And.intro hv hu)
      rw [free] at hit
      exact Finset.not_mem_empty _ hit

theorem indepNum_eq_alpha (e p : Order n) (proper : Packing.Proper e p) :
    (graph e p).indepNum = Packing.alpha e p := by
  apply Nat.le_antisymm
  · obtain ⟨S,ind,card⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := graph e p)
    rw [←card]
    exact Packing.pack_le e p S ((independent_iff e p proper S).mp ind)
  · obtain ⟨S,free,card⟩ := Packing.max_pack e p
    rw [←card]
    exact SimpleGraph.IsIndepSet.card_le_indepNum ((independent_iff e p proper S).mpr free)

theorem independence_bound (e p : Order n) (proper : Packing.Proper e p) :
    3 * (graph e p).indepNum ≤ n := by
  obtain ⟨a,level⟩ := Packing.ground_attained e p
  have h := WiringSoftGround.lower e p (bits a)
  rw [level, Packing.ground_eq] at h
  rw [indepNum_eq_alpha e p proper]
  omega

theorem independence_exact (e p : Order n) (proper : Packing.Proper e p) :
    3 * (graph e p).indepNum = n ↔ HistoryCNF.BinarySAT (SharingCircle.word e p) := by
  rw [indepNum_eq_alpha e p proper, Packing.packing_sat_iff]

/-- A real theta-body certificate for a finite simple graph. The empty option is
the unit handle. Mathlib's PSD condition includes symmetry and tests all real vectors. -/
structure Table {V : Type*} [Fintype V] (G : SimpleGraph V) where
  M : Matrix (Option V) (Option V) ℝ
  positive : M.PosSemidef
  unit : M none none = 1
  diagonal : ∀ i, M (some i) (some i) = M none (some i)
  exclusive : ∀ {i j}, G.Adj i j → M (some i) (some j) = 0

def mass {V : Type*} [Fintype V] {G : SimpleGraph V} (T : Table G) : ℝ :=
  ∑ i, T.M none (some i)

noncomputable def theta {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (Set.range (mass (G := G)))

/-- A positive semidefinite table bounds the total marginal on a three-clique
by the squared norm of its handle. -/
theorem three_clique {V : Type*} [Fintype V] {G : SimpleGraph V} (T : Table G) (u v w : V)
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) :
    T.M none (some u) + T.M none (some v) + T.M none (some w) ≤ 1 := by
  let sites : Fin 4 → Option V := ![none,some u,some v,some w]
  let signs : Fin 4 → ℝ := ![1,-1,-1,-1]
  have nonnegative := (T.positive.submatrix sites).2 signs
  have handle (i : V) : T.M (some i) none = T.M none (some i) := by
    simpa using T.positive.isHermitian.apply none (some i)
  simp [signs,sites,dotProduct,Matrix.mulVec,Fin.sum_univ_four,Matrix.submatrix_apply,
    T.unit,T.diagonal,handle,T.exclusive uv,T.exclusive uv.symm,
    T.exclusive uw,T.exclusive uw.symm,T.exclusive vw,T.exclusive vw.symm] at nonnegative
  linarith

/-- Each station is a three-clique and each site occurs once in each of the
three permutation columns. -/
theorem mass_bound (e p : Order n) (proper : Packing.Proper e p) (T : Table (graph e p)) :
    3 * mass T ≤ (n : ℝ) := by
  have row (i : Fin n) : T.M none (some i) + T.M none (some (e i)) + T.M none (some (p i)) ≤ 1 :=
    three_clique T i (e i) (p i) (same_row_edge e p proper (i,0))
      (same_row_edge e p proper (i,1)) (same_row_edge e p proper (i,2))
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_one] at all
  rw [Equiv.sum_comp e (fun i => T.M none (some i)),
    Equiv.sum_comp p (fun i => T.M none (some i))] at all
  unfold mass
  linarith

end PhysicalPnp.WiringProjective.Theta
