import PhysicalPnp.IncidenceBagFormula
import PhysicalPnp.SpectralRawFormula

/-! Check a proposed chart against the actual parsed numeric words. Clause
and literal order and duplicate copies are immaterial. The empty clause is
a retained member of the clause set. Distinct hidden variables must have
distinct public names, so joins cannot introduce unadvertised independent
copies of an existing public variable. -/
namespace PhysicalPnp.IncidenceBag.Formula

open Std.Sat

structure Chart where
  tree : Tree 0 0
  names : Vector ℕ (count tree)

def chartFormula (chart : Chart) : CNF ℕ :=
  (fragment chart.tree Fin.elim0 (chart.names.get∘index chart.tree)).closed

def normal (f : CNF ℕ) : Finset (Finset (ℕ×Bool)) := (f.map List.toFinset).toFinset

theorem normal_eval (f : CNF ℕ) (a : ℕ→Bool) :
    f.eval a=true ↔ ∀ s ∈ normal f,∃ l ∈ s,a l.1=l.2 := by
  simp [normal,CNF.eval,CNF.Clause.eval,List.all_eq_true,List.any_eq_true]

theorem same_normal {f g : CNF ℕ} (h : normal f=normal g) (a : ℕ→Bool) :
    f.eval a=g.eval a := Bool.eq_iff_iff.mpr (by rw [normal_eval,normal_eval,h])

def accepts (chart : Chart) (f : CNF ℕ) : Bool :=
  decide chart.names.toList.Nodup && (normal f == normal (chartFormula chart))

theorem accepts_iff (chart : Chart) (f : CNF ℕ) : accepts chart f=true ↔
    chart.names.toList.Nodup ∧ normal f=normal (chartFormula chart) := by simp [accepts]

/-- Translate a dense vector back to the original, possibly very large
numeric names. Unlisted names receive false. -/
def assignment (names : Vector ℕ n) (s : Bits n) (v : ℕ) : Bool :=
  let j:=names.toList.idxOf v
  if room:j<n then s ⟨j,room⟩ else false

theorem assignment_names (names : Vector ℕ n) (s : Bits n) (nd : names.toList.Nodup) :
    (assignment names s)∘names.get=s := by
  funext i
  have same : names.toList.idxOf (names.get i)=i.val := by
    simpa [Vector.get] using List.idxOf_getElem nd i.val (by simp)
  simp [assignment,Function.comp_def,same,i.isLt]

theorem chart_eval (chart : Chart) (f : CNF ℕ) (valid : accepts chart f=true) (a : ℕ→Bool) :
    f.eval a=(chart.tree.evaluate nilBits ((witnessEquiv chart.tree).symm (a∘chart.names.get))).1 := by
  rw [same_normal ((accepts_iff ..).mp valid).2 a]
  have same : a∘(Fin.elim0 : Fin 0→ℕ)=nilBits := Subsingleton.elim .. 
  simpa only [chartFormula,Fragment.read,witnessEquiv,same,Function.comp_assoc] using
    congrArg Prod.fst (fragment_eval chart.tree Fin.elim0 (chart.names.get∘index chart.tree) a)

/-- Every candidate on either representation determines a candidate on the
other; in particular an abstract witness reconstructs a numeric model. -/
theorem witness_eval (chart : Chart) (f : CNF ℕ) (valid : accepts chart f=true) (w : chart.tree.Witness) :
    f.eval (assignment chart.names (witnessEquiv chart.tree w))=(chart.tree.evaluate nilBits w).1 := by
  rw [chart_eval chart f valid,assignment_names _ _ ((accepts_iff ..).mp valid).1,Equiv.symm_apply_apply]

theorem corresponds (chart : Chart) (f : CNF ℕ) (valid : accepts chart f=true) :
    verdict chart.tree=true ↔ ∃ a,f.eval a=true := by
  rw [verdict_iff]
  constructor
  · rintro ⟨w,yes⟩; exact ⟨_,(witness_eval chart f valid w).trans yes⟩
  · rintro ⟨a,yes⟩; exact ⟨_,(chart_eval chart f valid a).symm.trans yes⟩

/-- None signals a malformed input or a rejected chart. Some false is a
checked SAT-negative verdict for the original file. -/
def check (x : Word) (chart : Chart) : Option Bool := do
  let f ← HistoryCNF.parse x
  if accepts chart f then return verdict chart.tree else none

theorem checked (x : Word) (chart : Chart) (b : Bool) (done : check x chart=some b) :
    b=HistoryCNF.binarySATLanguage x := by
  unfold check at done
  cases parsed:HistoryCNF.parse x with
  | none=>simp [parsed] at done
  | some f=>
    by_cases good:accepts chart f=true
    · simp [parsed,good] at done
      subst b
      apply Bool.eq_iff_iff.mpr
      rw [corresponds chart f good,HistoryCNF.binarySATLanguage_correct]
      simp [HistoryCNF.BinarySAT,parsed]
    · simp [parsed,good] at done

theorem malformed (x : Word) (h : HistoryCNF.parse x=none) (chart : Chart) : check x chart=none := by
  simp [check,h]

end PhysicalPnp.IncidenceBag.Formula
