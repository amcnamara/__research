import PhysicalPnp.IsingPatchNetwork

/-! Locally consistent spin laws on the square patches and their private
cables. Every agreement used here is calculated from a two-site table. -/

namespace PhysicalPnp.IsingPatchMarginals

open IsingPatchNetwork (Cable width Spin row terminal like)

abbrev Step (X : Type*) := X × X × Bool

/-- A false sign prefers equality; the last step prefers opposite spins. -/
def along : (n : ℕ) → X → X → (Fin n → X) → Fin (n+1) → Step X
  | 0,l,r,_ => fun _ => (l,r,true)
  | n+1,l,r,u => Fin.cons (l,u 0,false) (along n (u 0) r (Fin.tail u))

def read (x : IsingPatchNetwork.Field len) : Spin len → Bool
  | .inl (i,r,c) => x.1 i r c
  | .inr ⟨e,k⟩ => x.2 e k

def label (len : Cable N → ℕ) : Spin len → Fin N
  | .inl (i,_,_) => i
  | .inr ⟨e,_⟩ => e.1.val.1

def left (len : Cable N → ℕ) (e : Cable N) : Spin len := .inl (e.1.val.1,row e.1.val.2 e.2,0)
def right (len : Cable N → ℕ) (e : Cable N) : Spin len := .inl (e.1.val.2,row e.1.val.1 e.2,0)
def hidden (len : Cable N → ℕ) (e : Cable N) (j : Fin (len e)) : Spin len := .inr ⟨e,j⟩

abbrev PatchEdge (N : ℕ) := Fin N × Fin (width N+1) × Fin (width N)
abbrev Bond (len : Cable N→ℕ) := PatchEdge N ⊕ PatchEdge N ⊕ (Σ e : Cable N, Fin (len e+1))

def edge (len : Cable N → ℕ) : Bond len → Step (Spin len)
  | .inl (i,r,c) => (.inl (i,r,c.castSucc),.inl (i,r,c.succ),false)
  | .inr (.inl (i,c,r)) => (.inl (i,r.castSucc,c),.inl (i,r.succ,c),false)
  | .inr (.inr ⟨e,j⟩) => along (len e) (left len e) (right len e) (hidden len e) j

def cost (s : X→Bool) (p : Step X) :=
  if p.2.2 then like (s p.1) (s p.2.1) else HotChain.mismatch (s p.1) (s p.2.1)

theorem wire (s : X→Bool) (n : ℕ) (l r : X) (u : Fin n→X) :
    (∑ j, cost s (along n l r u j))=HotChain.energy n (s l) (!(s r)) (fun j => s (u j)) := by
  induction n generalizing l with
  | zero => simp [along,cost,like,HotChain.energy]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [along,Fin.cons_zero,Fin.cons_succ]
    rw [ih]
    rfl

theorem actual (len : Cable N → ℕ) (x : IsingPatchNetwork.Field len) :
    (∑ e : Bond len,cost (read x) (edge len e))=IsingPatchNetwork.energy len x := by
  simp only [Bond,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,edge,wire]
  simp only [cost,read,IsingPatchNetwork.energy,IsingConsensus.energy,IsingConsensus.line,Bool.false_eq_true,if_false,
    left,right,hidden,terminal,if_true,Finset.sum_add_distrib,Fintype.sum_prod_type]
  exact (Nat.add_assoc _ _ _).symm

section LocalTable

variable {m : ℕ} (len : Cable (2*m+1) → ℕ)

def predicted (p : Step (Spin len)) :=
  let q := IsingMarginalGrid.agreement m (label len) p.1 p.2.1
  if p.2.2 then q else 1-q

private theorem predicted_wire (hm : 0<m) (n : ℕ) (l r : Spin len) (u : Fin n→Spin len)
    (same : ∀ j,label len (u j)=label len l) (diff : label len l≠label len r) :
    (∑ j,predicted len (along n l r u j))=IsingCovariance.pairAgreement m := by
  induction n generalizing l with
  | zero => simp [along,predicted,IsingMarginalGrid.agreement_eq hm,diff]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [along,Fin.cons_succ,Fin.cons_zero]
    rw [ih (u 0) (Fin.tail u) (fun j => (same j.succ).trans (same 0).symm) (fun h => diff ((same 0).symm.trans h))]
    simp [predicted,IsingMarginalGrid.agreement_eq hm,same]

theorem pseudo_energy (hm : 0<m) :
    (∑ e : Bond len,predicted len (edge len e))=4*(m:ℚ)^2-1 := by
  have cable (e : Cable (2*m+1)) := predicted_wire len hm (len e) (left len e) (right len e)
    (hidden len e) (fun _ => rfl) e.1.property.ne
  simp only [Bond,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,edge,cable]
  simp only [predicted,IsingMarginalGrid.agreement_eq hm,label,if_true,Bool.false_eq_true,if_false,sub_self,
    Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc _ = (Fintype.card (Cable (2*m+1)):ℚ)*IsingCovariance.pairAgreement m := by
             rw [Fintype.card_prod,Nat.cast_mul,mul_assoc]
       _ = _ := by rw [IsingPatchNetwork.cable_count,← (IsingCovariance.integer_gap hm).1,Nat.cast_mul,Nat.cast_ofNat]

/-- Every query whose underlying labels fit in the urn has a normalized table.
This includes all physical subsets of size at most 2m. -/
theorem context (sites : List (Spin len)) (room : (sites.toFinset.image (label len)).card≤2*m) :
    IsingMarginalGrid.extensions m (label len) ∅ ∅ sites=1 :=
  IsingMarginalGrid.normalized m (label len) sites room

theorem full_covariance (hm : 0<m) (c : Spin len→ℝ) :
    0≤∑ u,∑ v,c u*IsingCovariance.covariance m (label len u) (label len v)*c v :=
  IsingMarginalGrid.pullback_covariance_psd hm _ c

theorem no_global_law (hm : 0<m) (p : IsingPatchNetwork.Field len → ℚ) (pos : ∀ x,0≤p x) (norm : ∑ x,p x=1)
    (given : ∀ e : Bond len,(∑ x,p x*(cost (read x) (edge len e):ℚ))=predicted len (edge len e)) : False := by
  have mean : (∑ x,p x*(IsingPatchNetwork.energy len x:ℚ))=4*(m:ℚ)^2-1 := by
    simp_rw [← actual,Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_congr rfl (fun e _ => given e),pseudo_energy len hm]
  have bound : 4*(m:ℚ)^2≤∑ x,p x*(IsingPatchNetwork.energy len x:ℚ) := calc
    _ = ∑ x,p x*(4*(m:ℚ)^2) := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast IsingPatchNetwork.lower m len x) (pos x)
  linarith only [bound,mean]

end LocalTable
end PhysicalPnp.IsingPatchMarginals
