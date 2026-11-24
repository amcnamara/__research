import PhysicalPnp.PaddedOracleExtension
import PhysicalPnp.OracleWriter
import Mathlib.Data.Finsupp.Encodable

/-! For a single fixed external binary memory, the finite deterministic
and witness-checking oracle tape machines recognize exactly the same
languages within their polynomial clocks. Any prescribed finite initial
region of memory can simultaneously be retained. -/
namespace PhysicalPnp.PaddedOracle

open OraclePhysical

def EqualClasses (a : Memory) : Prop := ∀ L : Language, Native.InP a L ↔ Native.InNP a L

theorem collapse_extending (B : ℕ) (base : Memory) :
    ∃ a : Memory, (∀ w : Word, w.length ≤ B → a w = base w) ∧ EqualClasses a := by
  classical
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ →₀ ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  obtain ⟨codes, onto⟩ := exists_surjective_nat (Native.Code × Polynomial ℕ × Polynomial ℕ)
  let q : Budgets := fun i => (codes i).2.2
  let s : Budgets := fun i => (codes i).2.1
  let V : Verifiers := fun i x w => Native.tree (codes i).1 ((q i).eval x.length) x w
  let a := withBackground V (later q B) s base
  refine ⟨a, unchanged V q s B base, fun L => ⟨Native.p_subset_np a L, ?_⟩⟩
  rintro ⟨machine, cert, ticks, language⟩
  obtain ⟨i, code⟩ := onto (machine,cert,ticks)
  have answer (x : Word) : a (address (later q B) i x) = L x := by
    apply Bool.eq_iff_iff.mpr
    calc
      a (address (later q B) i x) = true ↔
          ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run a = true := by
        simpa only [fetch, UniqueProbeTranscript.Tree.run, a] using
          (extending_read V q s B base i x (fun w _ O t r mem => Native.tree_within _ _ x w O t r mem)).2
      _ ↔ L x = true := by simpa [V,q,s,code] using (language x).symm
  have same : a ∘ (address (later q B) i) = L := funext answer
  rw [← same]
  exact OracleWriter.pullback _ (native_address (later q B) i) a

theorem native_collapse : ∃ a : Memory, EqualClasses a := by
  obtain ⟨a, _, all⟩ := collapse_extending 0 (fun _ => false)
  exact ⟨a,all⟩

end PhysicalPnp.PaddedOracle
