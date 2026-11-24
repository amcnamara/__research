import PhysicalPnp.PaddedOracleExtension
import PhysicalPnp.OracleWriter
import PhysicalPnp.OracleMachineCatalog

/-! For a single fixed external binary memory, the finite deterministic
and witness-checking oracle tape machines recognize exactly the same
languages within their polynomial clocks. Any prescribed finite initial
region of memory can simultaneously be retained. -/
namespace PhysicalPnp.PaddedOracle

open OraclePhysical

def EqualClasses (a : Memory) : Prop := ∀ L : Language, Native.InP a L ↔ Native.InNP a L

/-- A fresh-output ordinary tape writer reduces every relative verifier
language to one addressed membership bit in the same memory. -/
def Represents (a : Memory) : Prop := ∀ L : Language, Native.InNP a L →
  ∃ f : Word → Word, MachineReduction.Writes f ∧ a ∘ f = L

private def listed : Verifiers := fun i x w =>
  let t := Catalog.entry i
  Native.tree t.1 (Catalog.ticks t.2.2 x.length) x w

/-- A terminating membership program for one positive memory. Its only
external data is the finite list of addresses whose background value is true. -/
def effective (B : ℕ) (marks : List Word) : Memory :=
  assembleMemory listed (fun i n => Catalog.ticks (Catalog.entry i).2.2 n + B)
    (fun i n => Catalog.ticks (Catalog.entry i).2.1 n) (fun w => marks.contains w)

private noncomputable def queryBudget (i : ℕ) := (Catalog.semantic i).2.2
private noncomputable def certificate (i : ℕ) := (Catalog.semantic i).2.1

private theorem effective_eq (B : ℕ) (marks : List Word) :
    effective B marks = withBackground listed (later queryBudget B) certificate (fun w => marks.contains w) := by
  unfold effective withBackground
  simp only [later_eval,queryBudget,certificate,Catalog.semantic,Catalog.eval_poly]

theorem effective_keeps (B : ℕ) (marks : List Word) (w : Word) (bound : w.length ≤ B) :
    effective B marks w = marks.contains w := by
  rw [effective_eq]
  exact unchanged _ _ _ _ _ _ bound

theorem effective_represents (B : ℕ) (marks : List Word) : Represents (effective B marks) := by
  let a := effective B marks
  intro L
  rintro ⟨machine,cert,ticks,language⟩
  obtain ⟨i,code⟩ := Catalog.semantic_onto (machine,cert,ticks)
  have table : (Catalog.entry i).1 = machine := congrArg Prod.fst code
  have size : certificate i = cert := congrArg (fun c => c.2.1) code
  have time : queryBudget i = ticks := congrArg (fun c => c.2.2) code
  have numeric (n : ℕ) : Catalog.ticks (Catalog.entry i).2.2 n = ticks.eval n := by
    rw [← time,queryBudget,Catalog.semantic,Catalog.eval_poly]
  have addressBound (x w : Word) : Within (listed i x w) ((queryBudget i).eval x.length) := by
    rw [time]
    simpa only [listed,numeric] using Native.tree_within (Catalog.entry i).1 (ticks.eval x.length) x w
  have answer (x : Word) : a (address (later queryBudget B) i x) = L x := by
    apply Bool.eq_iff_iff.mpr
    calc
      a (address (later queryBudget B) i x) = true ↔
          ∃ w : Word, w.length ≤ (certificate i).eval x.length ∧ (listed i x w).run a = true := by
        dsimp only [a]
        rw [effective_eq]
        exact (extending_read listed queryBudget certificate B (fun w => marks.contains w) i x
          (fun w _ => addressBound x w)).2
      _ ↔ L x = true := by simpa only [listed,table,size,numeric] using (language x).symm
  exact ⟨address (later queryBudget B) i,native_address (later queryBudget B) i,funext answer⟩

/-- An arbitrary base contributes only its finitely many positive entries through B. -/
def prefixMarks (B : ℕ) (base : Memory) : List Word := (witnesses B).filter base

theorem prefix_contains (B : ℕ) (base : Memory) (w : Word) (short : w.length ≤ B) :
    (prefixMarks B base).contains w = base w := by
  apply Bool.eq_iff_iff.mpr
  simp [prefixMarks,mem_witnesses,short]

theorem represents_extending (B : ℕ) (base : Memory) :
    ∃ a : Memory, (∀ w : Word, w.length ≤ B → a w = base w) ∧ Represents a :=
  ⟨effective B (prefixMarks B base),fun w short =>
    (effective_keeps B _ w short).trans (prefix_contains B base w short),effective_represents B (prefixMarks B base)⟩

theorem equal_of_represents {a : Memory} (all : Represents a) : EqualClasses a := by
  intro L
  refine ⟨Native.p_subset_np a L, fun verifier => ?_⟩
  obtain ⟨f, writer, rfl⟩ := all L verifier
  exact OracleWriter.pullback f writer a

theorem collapse_extending (B : ℕ) (base : Memory) :
    ∃ a : Memory, (∀ w : Word, w.length ≤ B → a w = base w) ∧ EqualClasses a := by
  obtain ⟨a,prefix_,all⟩ := represents_extending B base
  exact ⟨a,prefix_,equal_of_represents all⟩

theorem native_collapse : ∃ a : Memory, EqualClasses a := by
  obtain ⟨a, _, all⟩ := collapse_extending 0 (fun _ => false)
  exact ⟨a,all⟩

end PhysicalPnp.PaddedOracle
