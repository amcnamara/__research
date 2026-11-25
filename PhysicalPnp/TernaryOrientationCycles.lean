import PhysicalPnp.TernaryOrientationGrid
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Each block has one directed cycle. Any additional arc increases a
public block height. A balanced edge selection uses no increasing arc
and chooses every edge of a cycle or none of them. -/
namespace PhysicalPnp.TernaryOrientation.Cycles

variable {B J : Type*}

/-- Block b has length len b + 1, including the possible one-edge loop. -/
abbrev Vertex (len : B → ℕ) := (b : B) × Fin (len b+1)

abbrev Edge (len : B → ℕ) (J : Type*) := Vertex len ⊕ J

def next (len : B → ℕ) : Equiv.Perm (Vertex len) := Equiv.sigmaCongrRight (fun b => finRotate (len b+1))

def graph (len : B → ℕ) (bridges : Graph (Vertex len) J) : Graph (Vertex len) (Edge len J) :=
  ⟨Sum.elim id bridges.src,Sum.elim (next len) bridges.dst⟩

def chain (len : B → ℕ) (B₀ : Finset B) : Finset (Edge len J) :=
  (B₀.sigma (fun _ => Finset.univ)).map Function.Embedding.inl

@[simp] theorem mem_chain (len : B → ℕ) (Q : Finset B) (v : Vertex len) :
    Sum.inl v∈chain (J:=J) len Q ↔ v.1∈Q := by simp [chain]

@[simp] theorem bridge_not_mem (len : B → ℕ) (Q : Finset B) (j : J) : Sum.inr j∉chain len Q := by simp [chain]

theorem chain_size (len : B → ℕ) (Q : Finset B) : (chain (J:=J) len Q).card=∑ b∈Q,(len b+1) := by
  simp [chain,Finset.card_sigma]

variable [DecidableEq B] [Fintype B] [DecidableEq J] [Fintype J]

omit [Fintype B] [DecidableEq J] [Fintype J] in
private theorem internal_iff (len : B → ℕ) (bridges : Graph (Vertex len) J) (U : Finset (Vertex len)) :
    Balanced (graph len bridges) (U.map Function.Embedding.inl) ↔ ∀v,v∈U ↔ next len v∈U := by
  let G := graph len bridges
  have src (v : Vertex len) : census G.src (U.map Function.Embedding.inl) v = if v∈U then 1 else 0 := by
    rw [census_apply,Finset.sum_map]
    change (∑ w∈U,if w=v then 1 else 0) = _
    rw [Finset.sum_ite_eq']
  have dst (v : Vertex len) : census G.dst (U.map Function.Embedding.inl) (next len v) = if v∈U then 1 else 0 := by
    rw [census_apply,Finset.sum_map]
    change (∑ w∈U,if next len w=next len v then 1 else 0) = _
    simp only [(next len).injective.eq_iff,Finset.sum_ite_eq']
  constructor
  · intro h v
    have eq := DFunLike.congr_fun h (next len v)
    change census G.dst _ _=census G.src _ _ at eq
    rw [dst,src] at eq
    by_cases a : v∈U <;> by_cases b : next len v∈U <;> simp_all
  · intro h
    apply Finsupp.ext
    intro w
    obtain ⟨v,rfl⟩ := (next len).surjective w
    change census G.dst _ _ = census G.src _ _
    rw [dst,src]
    simp only [h v]

omit [DecidableEq B] [Fintype B] in
private theorem same_cycle (len : B → ℕ) (U : Finset (Vertex len)) (whole : ∀v,v∈U↔next len v∈U)
    (b : B) (j : Fin (len b+1)) : (⟨b,j⟩:Vertex len)∈U ↔ ⟨b,0⟩∈U := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have step := whole ⟨b,i.castSucc⟩
    change (⟨b,i.castSucc⟩:Vertex len)∈U ↔ ⟨b,finRotate (len b+1) i.castSucc⟩∈U at step
    rw [show finRotate (len b+1) i.castSucc=i.succ from finRotate_of_lt i.isLt] at step
    exact step.symm.trans ih

def selected (len : B → ℕ) (S : Finset (Edge len J)) := Finset.univ.filter fun b => Sum.inl ⟨b,0⟩∈S

omit [Fintype J] in
@[simp] theorem selected_chain (len : B → ℕ) (Q : Finset B) : selected len (chain (J:=J) len Q)=Q := by
  ext b; simp [selected]

omit [Fintype B] [DecidableEq J] [Fintype J] in
private theorem chain_balanced (len : B → ℕ) (bridges : Graph (Vertex len) J) (Q : Finset B) :
    Balanced (graph len bridges) (chain len Q) := by
  apply (internal_iff ..).mpr
  rintro ⟨b,i⟩
  simp [next]

omit [Fintype J] in
theorem balanced_iff (len : B → ℕ) (bridges : Graph (Vertex len) J) (height : B → ℕ)
    (forward : ∀j,height (bridges.src j).1 < height (bridges.dst j).1) (S : Finset (Edge len J)) :
    Balanced (graph len bridges) S ↔ S=chain len (selected len S) := by
  constructor
  · intro balanced
    have strict (j : J) : Sum.inr j ∉ S := by
      intro mem
      have same := level_on_balanced (graph len bridges) (fun v => height v.1)
        (fun e => by cases e with | inl v => exact le_rfl | inr j => exact (forward j).le) S balanced (.inr j) mem
      exact (forward j).ne same
    let U : Finset (Vertex len) := Finset.univ.filter fun v => Sum.inl v ∈ S
    have all_internal : S=U.map Function.Embedding.inl := by
      ext e; cases e <;> simp [U,strict]
    have whole := (internal_iff len bridges U).mp (all_internal ▸ balanced)
    ext e; cases e with
    | inl v =>
      rw [mem_chain]
      simpa [U,selected] using same_cycle len U whole v.1 v.2
    | inr j => simp [strict]
  · intro eq
    exact eq ▸ chain_balanced len bridges (selected len S)

variable (R : Type*) [CommRing R]

theorem coefficient_product (len : B → ℕ) (bridges : Graph (Vertex len) J) (height : B → ℕ)
    (forward : ∀j,height (bridges.src j).1 < height (bridges.dst j).1) :
    MvPolynomial.coeff (outdegree (graph len bridges)) (polynomial R (graph len bridges))=
      ∏b : B,((-1:R)^(len b+1)+1) := by
  rw [coefficient,←Finset.sum_filter,Finset.prod_add_one,Finset.powerset_univ]
  symm
  apply Finset.sum_bij (fun Q _ => chain (J:=J) len Q)
  · intro Q _; simpa using chain_balanced len bridges Q
  · intro Q _ W _ eq; simpa using congrArg (selected len) eq
  · intro S mem
    refine ⟨selected len S,Finset.mem_univ _,?_⟩
    exact ((balanced_iff len bridges height forward S).mp (Finset.mem_filter.mp mem).2).symm
  · intro Q _
    rw [chain_size,Finset.prod_pow_eq_pow_sum]

theorem even_coefficient (len : B → ℕ) (bridges : Graph (Vertex len) J) (height : B → ℕ)
    (forward : ∀j,height (bridges.src j).1 < height (bridges.dst j).1) (even : ∀b,Even (len b+1)) :
    MvPolynomial.coeff (outdegree (graph len bridges)) (polynomial R (graph len bridges))=2^Fintype.card B := by
  rw [coefficient_product R len bridges height forward]
  simp [(even _).neg_one_pow,one_add_one_eq_two]

theorem odd_cancellation (len : B → ℕ) (bridges : Graph (Vertex len) J) (height : B → ℕ)
    (forward : ∀j,height (bridges.src j).1 < height (bridges.dst j).1) (b : B) (odd : Odd (len b+1)) :
    MvPolynomial.coeff (outdegree (graph len bridges)) (polynomial R (graph len bridges))=0 := by
  rw [coefficient_product R len bridges height forward]
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [odd.neg_one_pow])

end PhysicalPnp.TernaryOrientation.Cycles
