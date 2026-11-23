import PhysicalPnp.ParityBasisCost
import PhysicalPnp.ParityCutRank

/-! Compute the rank of selected public Boolean columns by eliminating
their coordinate rows. The result equals the dimension of their span in
the finite-field model of a communication cut. -/
namespace PhysicalPnp.ParityBasis

open ParityCutRank (Space bit word columnMap)

/-- Replace unselected columns by zero, without renumbering the input. -/
def masked (C : Fin t→Word k) (S : Row t) (i : Fin t) : Word k :=
  if i∈S then C i else zero k

def coordinateRows (C : Fin t→Word k) (S : Row t) (j : Fin k) : Row t :=
  S.filter (fun i=>C i j)

/-- Take one dense snapshot of the chosen inputs and the transposed
coordinate columns before pivoting. -/
def coordinateTable (C : Fin t→Word k) (S : Row t) : Vector (Dense.Bits t) k :=
  let selected := Dense.encode S
  Vector.ofFn (fun j : Fin k=>Vector.ofFn (fun i : Fin t=>selected[i.val] && C i j))

def rankReport (C : Fin t→Word k) (S : Row t) : Dense.Report t k :=
  let table := coordinateTable C S
  Dense.eliminate k (fun j=>table[j.val])

def subrank (C : Fin t→Word k) (S : Row t) : ℕ := (rankReport C S).plan.rank

theorem rankReport_plan (C : Fin t→Word k) (S : Row t) :
    (rankReport C S).plan=build k (coordinateRows C S) := by
  rw [rankReport,Dense.eliminate_eq]
  apply congrArg (build k)
  funext j
  ext i
  simp [coordinateTable,Dense.encode,coordinateRows]

theorem rankReport_cost (C : Fin t→Word k) (S : Row t) :
    (rankReport C S).siteReads≤(2*t+1)*k^2 ∧ (rankReport C S).xors≤t*k^2 ∧
    (rankReport C S).pivotEntries≤t*k := Dense.cost _ _

theorem subrank_build (C : Fin t→Word k) (S : Row t) :
    subrank C S=(build k (coordinateRows C S)).rank := congrArg Plan.rank (rankReport_plan C S)

theorem bit_parity (s : Row n) (x : Word n) : bit (parity s x)=∑ i∈s,bit (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,←ih]
    exact (congrArg bit (ClauseWalsh.parity_insert i s h x)).trans (ParityCutRank.bit_add ..)

theorem coordinateRows_map (C : Fin t→Word k) (S : Row t) (x : Word t) :
    word k (rowWord (coordinateRows C S) x)=columnMap (masked C S) (word t x) := by
  funext j
  change bit (parity (coordinateRows C S j) x)=∑ i,bit (x i)*bit (masked C S i j)
  rw [bit_parity]
  have indices : coordinateRows C S j=Finset.univ.filter (fun i=>i∈coordinateRows C S j) := by ext i; simp
  rw [indices,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈S <;> cases c : C i j <;> simp [masked,coordinateRows,h,c,zero]

/-- Reachable Boolean outputs and members of the finite-field image are
in bijection even when the chosen set is empty or the columns repeat. -/
def rangeEquiv (C : Fin t→Word k) (S : Row t) :
    {y : Word k // ∃x,rowWord (coordinateRows C S) x=y} ≃ LinearMap.range (columnMap (masked C S)) := by
  apply Equiv.subtypeEquiv (word k)
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(coordinateRows_map C S x).symm⟩
  · rintro ⟨x,eq⟩
    obtain ⟨u,rfl⟩ := (word t).surjective x
    exact ⟨u,(word k).injective ((coordinateRows_map C S u).trans eq)⟩

theorem subrank_eq_finrank_range (C : Fin t→Word k) (S : Row t) :
    subrank C S=Module.finrank (ZMod 2) (LinearMap.range (columnMap (masked C S))) := by
  classical
  let e := (build_imageEquiv (coordinateRows C S)).symm.trans (rangeEquiv C S)
  have h := Fintype.card_congr e
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=LinearMap.range (columnMap (masked C S))),ZMod.card] at h
  rw [subrank_build]
  apply Nat.pow_right_injective (a:=2) (by decide)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

private def project (S : Row t) (x : Space t) : Space t := fun i=>if i∈S then x i else 0

private theorem range_mono (C : Fin t→Word k) {S T : Row t} (sub : S⊆T) :
    LinearMap.range (columnMap (masked C S)) ≤ LinearMap.range (columnMap (masked C T)) := by
  rintro y ⟨x,rfl⟩
  refine ⟨project S x,?_⟩
  funext j
  change (∑i,(project S x) i*bit (masked C T i j))=∑i,x i*bit (masked C S i j)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i∈S
  · simp [project,masked,hs,sub hs]
  · simp [project,masked,hs,zero]

private theorem columnMap_union (C : Fin t→Word k) (S T : Row t) (x : Space t) :
    columnMap (masked C (S∪T)) x =
    columnMap (masked C S) x+columnMap (masked C T) (project Sᶜ x) := by
  funext j
  change (∑i,x i*bit (masked C (S∪T) i j))=
    (∑i,x i*bit (masked C S i j))+(∑i,(project Sᶜ x) i*bit (masked C T i j))
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i∈S <;> by_cases ht : i∈T <;> simp [project,masked,hs,ht,zero]

theorem range_union (C : Fin t→Word k) (S T : Row t) :
    LinearMap.range (columnMap (masked C (S∪T)))=
    (LinearMap.range (columnMap (masked C S)) ⊔ LinearMap.range (columnMap (masked C T)) :
      Submodule (ZMod 2) (Space k)) := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨project Sᶜ x,rfl⟩,(columnMap_union C S T x).symm⟩
  · exact sup_le (range_mono C Finset.subset_union_left) (range_mono C Finset.subset_union_right)

/-- Three applications of the same dense rank algorithm give the number
of common syndrome dimensions across arbitrary selected column sets. -/
def cutRank (C : Fin t→Word k) (S T : Row t) : ℕ :=
  subrank C S+subrank C T-subrank C (S∪T)

theorem cutRank_eq (C : Fin t→Word k) (S T : Row t) :
    cutRank C S T=ParityCutRank.cutRank (columnMap (masked C S)) (columnMap (masked C T)) := by
  simp only [cutRank,subrank_eq_finrank_range,ParityCutRank.cutRank]
  rw [range_union C S T]

theorem live_count (C : Fin t→Word k) (S T : Row t) (target : Space k)
    (hit : ∃ x y,columnMap (masked C S) x+columnMap (masked C T) y=target) :
    (ParityCutStates.live (columnMap (masked C S)) (fun y=>target-columnMap (masked C T) y)).card=2^cutRank C S T := by
  rw [cutRank_eq]
  exact ParityCutRank.live_count _ _ _ hit

theorem memory_bits (C : Fin t→Word k) (S T : Row t) (target : Space k)
    (hit : ∃ x y,columnMap (masked C S) x+columnMap (masked C T) y=target)
    (send : Space t→Word b) (read : Word b→Space t→Bool)
    (ok : ∀x y,read (send x) y=true ↔ columnMap (masked C S) x=target-columnMap (masked C T) y) :
    cutRank C S T≤b := by
  rw [cutRank_eq]
  exact ParityCutRank.memory_bits _ _ _ hit send read ok

end PhysicalPnp.ParityBasis
