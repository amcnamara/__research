import PhysicalPnp.IncidenceBagDominance
import PhysicalPnp.IncidenceBagFormulaBoundary
import PhysicalPnp.HistoryWriterReduction

/-! One exposed clause and no exposed variables. For every original SAT file
the maximally informative row is unique. Its one flag is the original
decision. The fallback row is always physically realizable, including for
malformed and unsatisfiable inputs. The construction never calls a SAT test. -/
namespace PhysicalPnp.IncidenceBag.Gate

open Std.Sat
open Formula (rows_mem closed_variables)

def flag (b : Bool) : Row 0 1 := (nilBits,fun _ => b)

private theorem only_flag (r : Row 0 1) : r=flag (r.2 0) :=
  Prod.ext (Subsingleton.elim ..) (funext fun i => congrArg r.2 (Subsingleton.elim i 0))

/-- Variable zero is an enable bit. Its negative literal bypasses each
closed clause, and the original variables take slots one through n. -/
def guarded (F : CNF (Fin n)) : CNF (Fin (n+1)) :=
  F.map (fun c => (0,false)::c.relabel Fin.succ)

theorem guarded_eval (F : CNF (Fin n)) (a : Bits (n+1)) :
    (guarded F).eval a=if a 0 then F.eval (tailBits a) else true := by
  induction F with
  | nil => cases a 0 <;> simp [guarded]
  | cons c f ih =>
    change (CNF.Clause.eval a ((0,false)::c.relabel Fin.succ) && (guarded f).eval a)=_
    rw [ih]
    cases h:a 0 <;> simp [CNF.Clause.eval,tailBits,h]
    simp [CNF.Clause.relabel,List.any_map,Function.comp_def]

def tree (F : CNF (Fin n)) : Tree 0 1 :=
  Formula.closeVars (n+1) (.literal 0 0 true (.newClause (Formula.rows (n+1) (guarded F))))

private theorem flag_value (a : Bits (n+1)) (g : Bits 0) :
    mark (consBit false g) 0 (a 0 == true) = (flag (a 0)).2 := by
  funext i
  have e : i=0 := Fin.ext (by have := i.isLt; omega)
  rw [e]
  simp [mark,flag]

theorem possible (F : CNF (Fin n)) (b : Bool) :
    flag b ∈ (tree F).table ↔ b=false ∨ ∃ a, F.eval a=true := by
  change (nilBits,(flag b).2) ∈ (Formula.closeVars _ _).table ↔ _
  rw [closed_variables]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨⟨a',g⟩,node,eq⟩ := Finset.mem_image.mp h
    obtain ⟨⟨s,empty⟩,mem,e⟩ := Finset.mem_image.mp node
    cases e
    change (s,mark (consBit false empty) 0 (s 0 == true))=(a,(flag b).2) at eq
    rw [flag_value] at eq
    have bit : s 0=b := congrArg (fun r : Row (n+1) 1 => r.2 0) eq
    rw [Subsingleton.elim empty nilBits] at mem
    have ok := (rows_mem _ _).mp mem
    rw [guarded_eval,bit] at ok
    cases b with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨_,ok⟩
  · intro allowed
    obtain ⟨s,ok⟩ : ∃ s : Bits n, (if b then F.eval s else true)=true := by
      rcases allowed with rfl|⟨s,ok⟩
      · exact ⟨fun _ => false,rfl⟩
      · exact ⟨s,by cases b <;> simp [ok]⟩
    let a := consBit b s
    have mem : (a,nilBits) ∈ (Formula.rows _ (guarded F)).table := (rows_mem _ _).mpr (by
      simpa only [guarded_eval,a,head_cons,tail_cons] using ok)
    refine ⟨a,Finset.mem_image.mpr ⟨(a,consBit false nilBits),Finset.mem_image.mpr ⟨_,mem,rfl⟩,?_⟩⟩
    exact Prod.ext rfl (flag_value a nilBits)

def fromWord (x : Word) : Tree 0 1 :=
  match SpectralRawFormula.parse x with
  | none => tree ([[]] : CNF (Fin 0))
  | some p => tree p.formula

theorem on_raw (x : Word) (b : Bool) :
    flag b ∈ (fromWord x).table ↔ b=false ∨ HistoryCNF.binarySATLanguage x=true := by
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse x with
  | none => simp [fromWord,h,possible]
  | some p => simp [fromWord,h,possible]

/-- The same one-row storage budget suffices on every input. The flag's
value depends on SAT for the complete input, including rejection of bad syntax. -/
theorem singleton (x : Word) :
    (fromWord x).pruned={flag (HistoryCNF.binarySATLanguage x)} := by
  let b:=HistoryCNF.binarySATLanguage x
  have maxMem : flag b ∈ (fromWord x).table := (on_raw x b).mpr (by cases h:b <;> simp_all [b])
  obtain ⟨s,hs,ge⟩ := (pruned_cover _).enough _ maxMem
  have pin (r : Row 0 1) (mem : r ∈ (fromWord x).table) : Below r (flag b) := by
    refine ⟨Subsingleton.elim ..,fun i hit => ?_⟩
    have flagMem := (on_raw x (r.2 0)).mp ((only_flag r) ▸ mem)
    rw [Subsingleton.elim i 0] at hit
    rcases flagMem with gone|on
    · simp [hit] at gone
    · exact on
  have dominant : s=flag b := by
    rw [only_flag s]
    apply congrArg flag
    apply Bool.eq_iff_iff.mpr
    exact ⟨(pin s ((pruned_cover _).actual hs)).2 0,ge.2 0⟩
  rw [dominant] at hs
  apply Finset.ext
  intro r
  rw [Finset.mem_singleton]
  exact ⟨fun hr => pruned_rigid _ hr hs (pin r ((pruned_cover _).actual hr)),fun eq => eq ▸ hs⟩

def read (x : Word) : Bool := decide (flag true ∈ (fromWord x).pruned)

theorem read_eq : read=HistoryCNF.binarySATLanguage := by
  funext x
  simp only [read,singleton,Finset.mem_singleton]
  cases h:HistoryCNF.binarySATLanguage x <;> decide

theorem inP_iff : InP read ↔ PEqualsNP := by rw [read_eq,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.IncidenceBag.Gate
