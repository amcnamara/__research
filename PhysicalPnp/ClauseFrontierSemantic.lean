import PhysicalPnp.TotalWitnessBitGuard
import PhysicalPnp.SpectralRawFormula

/-! Future-language equivalence of the two children of one public CNF
variable. All remaining variables take the same values in both children. -/
namespace PhysicalPnp.ClauseFrontierSemantic

open Std.Sat (CNF)
open BinarySATRaw (meaning)
open TotalWitnessBit.Guard (guarded old extend)
open SpectralRawFormula (pack restrict)

def branch [DecidableEq α] (F : CNF α) (i : α) (bit : Bool) (a : α→Bool) :=
  F.eval (Function.update a i bit)

def Included [DecidableEq α] (F : CNF α) (i : α) (left right : Bool) : Prop :=
  ∀ a, branch F i left a=true → branch F i right a=true

def Same [DecidableEq α] (F : CNF α) (i : α) : Prop :=
  ∀ a, branch F i false a=branch F i true a

/-- Fresh external selector. The bypass is at zero; all old addresses are odd. -/
def tag : ℕ := 2

def guardRow : List BinarySATRaw.Literal := [([false,true],false),([],true)]

def rows (R : BinarySATRaw.Formula) := guardRow::guarded false R
def board (R : BinarySATRaw.Formula) := meaning (rows R)
def output (R : BinarySATRaw.Formula) := BinarySATRaw.code (rows R)

theorem parse_output (R : BinarySATRaw.Formula) : HistoryCNF.parse (output R)=some (board R) :=
  BinarySATRaw.parse_code _

private theorem old_update (a : ℕ→Bool) (bit : Bool) :
    old (Function.update a tag bit)=old a := by
  funext i
  change Function.update a tag bit (2*i+1)=a (2*i+1)
  exact Function.update_of_ne (by unfold tag; omega) _ _

/-- False selects the source-or-bypass language; true selects the bypass. -/
theorem branches (R : BinarySATRaw.Formula) (bit : Bool) (a : ℕ→Bool) :
    branch (board R) tag bit a=(a 0 || (!bit && (meaning R).eval (old a))) := by
  let x:=Function.update a tag bit
  change (((x tag == false || (x 0 == true || false)) && (meaning (guarded false R)).eval x))=_
  have sel : x tag=bit := Function.update_self ..
  have bypass : x 0=a 0 := Function.update_of_ne (by decide : 0≠tag) _ _
  rw [TotalWitnessBit.Guard.evaluates,sel,bypass,old_update]
  cases bit <;> cases h:a 0 <;> simp

/-- The same public constant completion works on both sides of the split. -/
theorem both_live (R : BinarySATRaw.Formula) (bit : Bool) :
    branch (board R) tag bit (fun _=>true)=true := by simp [branches]

theorem right_in_left (R : BinarySATRaw.Formula) : Included (board R) tag true false := by
  intro a h
  simpa [branches] using Bool.or_eq_true_iff.mpr (Or.inl (by simpa [branches] using h) :
    a 0=true ∨ (meaning R).eval (old a)=true)

theorem separating_iff (R : BinarySATRaw.Formula) :
    (∃ a, branch (board R) tag false a=true ∧ branch (board R) tag true a=false) ↔
    ∃ v, (meaning R).eval v=true := by
  constructor
  · rintro ⟨a,left,right⟩
    refine ⟨old a,?_⟩
    simpa [branches,(show a 0=false by simpa [branches] using right)] using left
  · rintro ⟨v,sat⟩
    refine ⟨extend false v,?_⟩
    simp [branches,TotalWitnessBit.Guard.extend_zero,TotalWitnessBit.Guard.old_extend,sat]

theorem inclusion_iff (R : BinarySATRaw.Formula) :
    Included (board R) tag false true ↔ ¬∃v,(meaning R).eval v=true := by
  rw [←separating_iff]
  constructor
  · rintro yes ⟨a,left,right⟩
    exact Bool.noConfusion ((yes a left).symm.trans right)
  · intro no a left
    cases h:branch (board R) tag true a with
    | false=> exact (no ⟨a,left,h⟩).elim
    | true=>rfl

theorem same_iff (R : BinarySATRaw.Formula) :
    Same (board R) tag ↔ ¬∃v,(meaning R).eval v=true := by
  rw [←inclusion_iff]
  exact ⟨fun eq a hit=>eq a ▸ hit,fun left a=>Bool.eq_iff_iff.mpr
    ⟨left a,right_in_left R a⟩⟩

private theorem tag_absent (R : BinarySATRaw.Formula) :
    tag∉SpectralRawFormula.occurrences (meaning (guarded false R)) := by
  intro found
  obtain ⟨c,hc,hl⟩:=List.mem_flatMap.mp found
  obtain ⟨l,hlit,eq⟩:=List.mem_map.mp hl
  obtain ⟨raw,hr,rfl⟩:=List.mem_map.mp hc
  obtain ⟨src,_,rfl⟩:=List.mem_map.mp hr
  obtain ⟨named,hm,rfl⟩:=List.mem_map.mp hlit
  rcases List.mem_cons.mp hm with rfl|tail
  · contradiction
  · obtain ⟨lit,_,rfl⟩:=List.mem_map.mp tail
    change Nat.bit true _ = tag at eq
    change 2*lit.1.foldr Nat.bit 0+1=2 at eq
    omega

/-- The usual dense parser retains the selector as coordinate zero, including
on inputs with aliases, repeated literals, empty clauses, or no clauses. -/
theorem names_first (R : BinarySATRaw.Formula) :
    (pack (board R)).names=tag::(0::SpectralRawFormula.occurrences (meaning (guarded false R))).dedup := by
  change (tag::0::SpectralRawFormula.occurrences (meaning (guarded false R))).dedup=_
  rw [List.dedup_cons_of_not_mem]
  exact fun h=>(List.mem_cons.mp h).elim (by decide : tag≠0) (tag_absent R)

def first (R : BinarySATRaw.Formula) : Fin (pack (board R)).names.length :=
  ⟨0,by rw [names_first]; simp⟩

theorem first_name (R : BinarySATRaw.Formula) : (pack (board R)).names.get (first R)=tag := by
  simp only [first,List.get_eq_getElem]
  generalize_proofs h
  rw [List.getElem_zero]; simp [names_first]

theorem packed_branch (F : CNF ℕ) (i : Fin (pack F).names.length) (bit : Bool) (a : ℕ→Bool) :
    branch (pack F).formula i bit (restrict (pack F) a)=branch F ((pack F).names.get i) bit a := by
  have inj : Function.Injective (pack F).names.get := List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  have assign : Function.update (restrict (pack F) a) i bit=
      restrict (pack F) (Function.update a ((pack F).names.get i) bit) := by
    funext j
    by_cases h:j=i
    · subst j; simp [restrict]
    · rw [Function.update_of_ne h]
      exact (Function.update_of_ne (inj.ne h) bit a).symm
  unfold branch
  rw [assign]
  let y:=Function.update a ((pack F).names.get i) bit
  exact (CNF.eval_relabel (pack F).names.get y (pack F).formula).symm.trans
    (congrArg (CNF.eval y) (SpectralRawFormula.restore F))

theorem packed_same (F : CNF ℕ) (i : Fin (pack F).names.length) :
    Same (pack F).formula i ↔ Same F ((pack F).names.get i) := by
  constructor
  · intro h a
    simpa only [packed_branch] using h (restrict (pack F) a)
  · intro h a
    rw [←SpectralRawFormula.restrict_extend F a,packed_branch,packed_branch]
    exact h _

theorem packed_included (F : CNF ℕ) (i : Fin (pack F).names.length) (l r : Bool) :
    Included (pack F).formula i l r ↔ Included F ((pack F).names.get i) l r := by
  constructor
  · intro h a
    simpa only [packed_branch] using h (restrict (pack F) a)
  · intro h a
    rw [←SpectralRawFormula.restrict_extend F a,packed_branch,packed_branch]
    exact h _

theorem first_same (R : BinarySATRaw.Formula) :
    Same (pack (board R)).formula (first R) ↔ ¬∃v,(meaning R).eval v=true := by
  rw [packed_same,first_name,same_iff]

theorem first_inclusion (R : BinarySATRaw.Formula) :
    Included (pack (board R)).formula (first R) false true ↔ ¬∃v,(meaning R).eval v=true := by
  rw [packed_included,first_name,inclusion_iff]

end PhysicalPnp.ClauseFrontierSemantic
