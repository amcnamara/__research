import PhysicalPnp.VerifierMaskBoundedRepair
import PhysicalPnp.VerifierMaskParityBlocks

/-! The bounded parity-repair reader needs exactly one level per doubled
positive clause. At depth t a file with exactly 3^(t+1) physical preimages
can therefore be satisfiable and receive no answer from this reader. -/

namespace PhysicalPnp.VerifierMaskParityBlocksDepth

open Std.Sat VerifierMaskParityRepair VerifierMaskBoundedRepair VerifierMaskParityBlocks
open VerifierMaskPropagation (Lit residual)

/-- Each successive pin occurs in the current residual formula. -/
def Occurring : CNF ℕ → List Lit → Prop
  | _, [] => True
  | F, l::ps => l∈F.flatten ∧ Occurring (residual F l) ps

private theorem map_has (f : α→β) (o : Option α) : (o.map f).isSome=o.isSome := by
  cases o <;> rfl

/-- A successful run is characterized by the existence of a path through
actual occurrence choices ending at a consistent all-odd system. -/
theorem search_iff_path (t : ℕ) (F : CNF ℕ) :
    (search t F).isSome=true ↔
      ∃ ps : List Lit, ps.length≤t ∧ Occurring F ps ∧ ∃a,OddRows (residuals ps F) a := by
  induction t generalizing F with
  | zero =>
    constructor
    · intro hit
      exact ⟨[],by simp,trivial,(oddModel_iff F).mp hit⟩
    · rintro ⟨ps,length,_,odd⟩
      have empty : ps=[] := List.length_eq_zero_iff.mp (by omega)
      subst ps
      exact (oddModel_iff F).mpr odd
  | succ t ih =>
    cases initial : oddModel F with
    | some a =>
      have cert := (oddModel_iff F).mp (by simp [initial])
      exact ⟨fun _=>⟨[],by simp,trivial,cert⟩,fun _=>by simp [search,initial]⟩
    | none =>
      simp only [search,initial,List.findSome?_isSome_iff]
      constructor
      · rintro ⟨l,mem,hit⟩
        rw [map_has] at hit
        obtain ⟨ps,length,path,odd⟩ := (ih _).mp hit
        exact ⟨l::ps,Nat.succ_le_succ length,⟨mem,path⟩,odd⟩
      · rintro ⟨ps,length,path,odd⟩
        cases ps with
        | nil =>
          have found := (oddModel_iff F).mpr odd
          simp [initial] at found
        | cons l ps =>
          refine ⟨l,path.1,?_⟩
          rw [map_has]
          exact (ih _).mpr ⟨ps,Nat.le_of_succ_le_succ length,path.2,odd⟩

theorem recover_iff (t m : ℕ) : (recover t (file m)).isSome=true ↔ m≤t := by
  constructor
  · intro hit
    have found : (search t (formula m)).isSome=true := by
      cases result : search t (formula m) with
      | none => simp [recover,parse,result] at hit
      | some a => rfl
    obtain ⟨ps,length,_,a,odd⟩:=(search_iff_path t (formula m)).mp found
    exact (pins_needed m ps a odd).trans length
  · intro bound
    apply (small_fiber t (file m) (by
      rw [fiber_card]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le bound))).mpr
    exact (HistoryCNF.binarySATLanguage_correct _).mpr ⟨_,parse m,_,satisfies m⟩

/-- The strictly smaller fiber hypothesis in the uniform success theorem
cannot include equality for this algorithm, at any depth including zero. -/
theorem boundary (t : ℕ) :
    HistoryCNF.binarySATLanguage (file (t+1))=true ∧
    Nat.card (VerifierProjectionLine.Fiber (file (t+1)) true)=3^(t+1) ∧
    recover t (file (t+1))=none := by
  refine ⟨(HistoryCNF.binarySATLanguage_correct _).mpr ⟨_,parse _,_,satisfies _⟩,fiber_card _,?_⟩
  cases outcome : recover t (file (t+1)) with
  | none => rfl
  | some w =>
    have impossible := (recover_iff t (t+1)).mp (by simp [outcome])
    omega

end PhysicalPnp.VerifierMaskParityBlocksDepth
