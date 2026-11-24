import PhysicalPnp.OraclePhysicalUntimed

/-! At a fixed length the sparse table has a short description despite
having exponentially many addresses. A one-bit advice value even
suffices for the unary decision. The lower bound concerns obtaining the
required information uniformly from the permitted memory interface. -/
namespace PhysicalPnp.OraclePhysical

/-- An optional n-bit address represents every sparse table at length n.
The constructor's information depends on the memory. -/
theorem short_description (a : Oracle) (sparse : Sparse a) (n : ℕ) :
    ∃key : Option (Fin n→Bool),∀x : Fin n→Bool,
      a (List.ofFn x)=decide (key=some x) := by
  classical
  by_cases marked : ∃v : Fin n→Bool,a (List.ofFn v)=true
  · obtain ⟨v,hit⟩:=marked
    refine ⟨some v,fun x=>?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Option.some.injEq]
    exact ⟨fun other=>List.ofFn_injective (sparse _ _ (by simp) hit other),fun eq=>eq ▸ hit⟩
  · refine ⟨none,fun x=>?_⟩
    cases h : a (List.ofFn x) with
    | false=>rfl
    | true=>exact False.elim (marked ⟨x,h⟩)

theorem description_count (n : ℕ) :
    Fintype.card (Option (Fin n→Bool))=2^n+1 ∧ 2^n+1≤2^(n+1) := by
  constructor
  · simp [Fintype.card_fun]
  · rw [pow_succ]
    have pos : 0<(2:ℕ)^n := by positivity
    omega

/-- Passing the length-dependent presence bit to the decoder directly
solves the unary decision with zero memory reads. -/
def advised (bit : Bool) (x : Word) : Reader :=
  .leaf (if x=unary x.length then bit else false)

theorem advice (a : Oracle) (x : Word) :
    (advised (slice a x.length) x).run a=language a x ∧ (advised (slice a x.length) x).cost a=0 := ⟨rfl,rfl⟩

end PhysicalPnp.OraclePhysical
