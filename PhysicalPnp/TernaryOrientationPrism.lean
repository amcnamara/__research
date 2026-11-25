import PhysicalPnp.TernaryOrientationCertificate

/-! Directed prisms consist of two parallel cycles with every rung
oriented from the first cycle to the second. Every vertex of a simple
prism has three distinct neighbors. A proper coloring is supplied for
both parities of the circumference. -/
namespace PhysicalPnp.TernaryOrientation.Prism

open Cycles
open TernaryGridPolynomial (Scalar)

def len (m : ℕ) (_ : Bool) := m
abbrev Node (m : ℕ) := Vertex (len m)
abbrev Arc (m : ℕ) := Edge (len m) (Fin (m+1))

def rungs (m : ℕ) : Graph (Node m) (Fin (m+1)) :=
  ⟨fun j => ⟨false,j⟩,fun j => ⟨true,j⟩⟩

def board (m : ℕ) := graph (len m) (rungs m)

theorem counts (m : ℕ) : Fintype.card (Node m)=2*(m+1) ∧ Fintype.card (Arc m)=3*(m+1) := by
  simp [Node,Arc,Vertex,Edge,len,Fintype.card_sigma,Fintype.card_sum,Fintype.sum_bool]
  omega

theorem small (m : ℕ) (v : Node m) : outdegree (board m) v≤2 :=
  small_of_injective (len m) _ (fun _ _ eq => by simpa [rungs] using eq) v

private theorem forward (m : ℕ) (j : Fin (m+1)) :
    Bool.toNat ((rungs m).src j).1 < Bool.toNat ((rungs m).dst j).1 := Nat.zero_lt_one

theorem even_audit (k : ℕ) : audit (len (2*k+3)) (rungs (2*k+3)) Bool.toNat=true := by
  apply (audit_ok ..).mpr
  exact ⟨fun _ => Nat.even_iff.mpr (by dsimp [len]; omega),forward _,fun _ _ e => by simpa [rungs] using e⟩

theorem coefficient_even (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.coeff (outdegree (board (2*k+3))) (polynomial R (board (2*k+3)))=4 := by
  rw [board,even_coefficient R _ _ Bool.toNat (forward _) (fun _ => Nat.even_iff.mpr (by dsimp [len]; omega))]
  norm_num

theorem coefficient_odd (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.coeff (outdegree (board (2*k+2))) (polynomial R (board (2*k+2)))=0 := by
  apply odd_cancellation R _ _ Bool.toNat (forward _) false
  exact ⟨k+1,by dsimp [len]; omega⟩

theorem reduced_even (k : ℕ) (index : Node (2*k+3) ≃ Fin n) (edges : Fin e ≃ Arc (2*k+3)) :
    TernaryGridPolynomial.coeff (table index edges (board (2*k+3))) (key index (outdegree (board (2*k+3))))=1 := by
  rw [reduced_coefficient _ _ _ (small _),coefficient_even]; decide

theorem reduced_odd (k : ℕ) (index : Node (2*k+2) ≃ Fin n) (edges : Fin e ≃ Arc (2*k+2)) :
    TernaryGridPolynomial.coeff (table index edges (board (2*k+2))) (key index (outdegree (board (2*k+2))))=0 := by
  rw [reduced_coefficient _ _ _ (small _),coefficient_odd]

/-- Alternate 0 and 1 up to the last vertex of each ring, then use 2.
Translate the second ring by one to satisfy every rung. -/
def stripe {m : ℕ} (j : Fin (m+1)) : Scalar := if j.val=m then 2 else if j.val%2=0 then 0 else 1

def coloring (m : ℕ) (v : Node m) : Scalar := stripe v.2 + (v.1.toNat : Scalar)

private theorem stripe_next {m : ℕ} (hm : 0<m) (j : Fin (m+1)) : stripe j≠stripe (finRotate (m+1) j) := by
  have zero : (0:Scalar)≠1 := by decide
  have first : (0:Scalar)≠2 := by decide
  have second : (1:Scalar)≠2 := by decide
  simp only [stripe,coe_finRotate,Fin.ext_iff,Fin.val_last]
  split_ifs <;> first | assumption | exact Ne.symm (by assumption) | omega

theorem proper (m : ℕ) (hm : 0<m) : Proper (board m) (coloring m) := by
  rintro (⟨b,j⟩|j)
  · change stripe j + (b.toNat : Scalar) ≠ stripe (finRotate (m+1) j) + (b.toNat : Scalar)
    simpa only [ne_eq,add_left_inj] using stripe_next hm j
  · change stripe j + (0:Scalar) ≠ stripe j + 1
    simp

def mate (v : Node m) : Node m := ⟨!v.1,v.2⟩

def neighbors (m : ℕ) (v : Node m) : Finset (Node m) := {next (len m) v,(next (len m)).symm v,mate v}

theorem mem_neighbors (m : ℕ) (v w : Node m) : w∈neighbors m v ↔ ∃ e : Arc m,
    ((board m).src e=v ∧ (board m).dst e=w) ∨ ((board m).src e=w ∧ (board m).dst e=v) := by
  simp only [neighbors,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨.inl v,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.inl ((next (len m)).symm v),Or.inr ⟨rfl,(next (len m)).apply_symm_apply _⟩⟩
    · obtain ⟨b,j⟩ := v; cases b
      · exact ⟨.inr j,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨.inr j,Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨(u|j),h⟩
    · change (u=v ∧ next (len m) u=w) ∨ (u=w ∧ next (len m) u=v) at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((next (len m)).symm_apply_apply _).symm)
    · change ((⟨false,j⟩:Node m)=v ∧ (⟨true,j⟩:Node m)=w) ∨ ((⟨false,j⟩:Node m)=w ∧ (⟨true,j⟩:Node m)=v) at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact Or.inr (Or.inr rfl)

private theorem different (m : ℕ) (hm : 2≤m) (v : Node m) : next (len m) v ≠ (next (len m)).symm v := by
  obtain ⟨b,j⟩ := v
  intro eq
  have h := (next (len m)).eq_symm_apply.mp eq
  have val := congrArg (fun w : Node m => w.2.val) h
  change (finRotate (m+1) (finRotate (m+1) j)).val=j.val at val
  simp only [coe_finRotate,Fin.ext_iff,Fin.val_last] at val
  split_ifs at val <;> omega

/-- In the full graph there is no vertex at which degree-at-most-two
peeling can take its first step. -/
theorem cubic (m : ℕ) (hm : 2≤m) (v : Node m) : (neighbors m v).card=3 := by
  have a : next (len m) v≠mate v := fun eq => by have h := congrArg Sigma.fst eq; cases v.1 <;> simp_all [mate,next]
  have b : (next (len m)).symm v≠mate v := fun eq => by have h := congrArg Sigma.fst eq; cases v.1 <;> simp_all [mate,next]
  simp [neighbors,different m hm v,a,b]

end PhysicalPnp.TernaryOrientation.Prism
