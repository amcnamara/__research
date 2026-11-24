import PhysicalPnp.ClauseTwoTerminalSharedBoundary

/-! Balance the positive and negative occurrences of every original variable
without introducing a variable or changing any truth value of the CNF. -/
namespace PhysicalPnp.ClauseTwoTerminal.Balance

open Std.Sat
open LocalReferenceSpin (Formula literalCount)

def opposite (l : α×Bool) : α×Bool := (l.1,!l.2)

/-- Together with its source occurrence, this extra clause contributes two
true and two false literals under every assignment. -/
def tautology (l : α×Bool) : CNF.Clause α := [opposite l,l,opposite l]

def pad (F : CNF α) : CNF α := F ++ F.flatten.map tautology

private theorem row_true (l : α×Bool) (a : α→Bool) : (tautology l).eval a=true := by
  rcases l with ⟨i,b⟩
  cases b <;> cases v : a i <;> simp [tautology,opposite,CNF.Clause.eval,v]

@[simp] theorem eval (F : CNF α) (a : α→Bool) : (pad F).eval a=F.eval a := by
  have all : (F.flatten.map tautology).all (fun c=>c.eval a)=true :=
    List.all_eq_true.mpr fun _ h=>by obtain ⟨l,_,rfl⟩:=List.mem_map.mp h; exact row_true l a
  change (F ++ F.flatten.map tautology).all _=F.all _
  rw [List.all_append,all,Bool.and_true]

theorem clause_count (F : CNF α) : (pad F).length=F.length+F.flatten.length := by
  simp only [pad,List.length_append,List.length_map]

theorem occurrence_count (F : CNF α) : (pad F).flatten.length=4*F.flatten.length := by
  have triple (ls : List (α×Bool)) : (ls.map tautology).flatten.length=3*ls.length := by
    induction ls with
    | nil=>rfl
    | cons l ls ih=>simp [tautology,List.flatten_cons,Nat.mul_succ] at ih ⊢; omega
  rw [pad,List.flatten_append,List.length_append,triple]
  omega

theorem true_count (F : CNF α) (a : α→Bool) :
    (pad F).flatten.countP (fun l=>a l.1==l.2)=2*F.flatten.length := by
  let hit (l : α×Bool) := a l.1==l.2
  have both (ls : List (α×Bool)) :
      ls.countP hit+(ls.map tautology).flatten.countP hit=2*ls.length := by
    induction ls with
    | nil=>rfl
    | cons l ls ih=>
      rcases l with ⟨i,b⟩
      simp only [List.map_cons,List.flatten_cons,List.countP_append,List.length_cons,Nat.mul_succ]
      cases b <;> cases v : a i <;>
        simp [tautology,opposite,List.countP_cons,hit,v] at ih ⊢ <;> omega
  simpa [pad,List.countP_append,hit] using both F.flatten

theorem occurrences_evenly_split [DecidableEq α] (F : CNF α) (i : α) (b : Bool) :
    (pad F).flatten.count (i,b)=2*(F.flatten.map Prod.fst).count i := by
  have both (ls : List (α×Bool)) :
      ls.count (i,b)+(ls.map tautology).flatten.count (i,b)=2*(ls.map Prod.fst).count i := by
    induction ls with
    | nil=>rfl
    | cons l ls ih=>
      rcases l with ⟨j,c⟩
      simp only [List.map_cons,List.flatten_cons,List.count_append]
      by_cases eq:j=i
      · subst j; cases b <;> cases c <;> simp [tautology,opposite,List.count_cons] <;> omega
      · simp [tautology,opposite,List.count_cons,eq,Ne.symm eq]; omega
  simpa [pad,List.count_append] using both F.flatten

theorem flat_size (F : Formula n) : F.flatten.length=literalCount F := by
  simp [literalCount,List.length_flatten]

def panelFile (F : Formula n) := Codec.encode (publish (pad F))

def translate (w : Word) : Word :=
  match SpectralRawFormula.parse w with
  | none=>[]
  | some p=>panelFile p.formula

theorem shared (F : Formula n) : Pins.Shared (panelFile F) ↔ ∃a,F.eval a=true := by
  rw [Pins.shared_file, panelFile,standalone]
  simp

theorem raw (w : Word) : Pins.Shared (translate w) ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  cases parsed : SpectralRawFormula.parse w with
  | none=>simp [translate,parsed,Pins.Shared,Codec.parse,Codec.getNumber]
  | some p=>simp [translate,parsed,shared]

theorem original (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (zs : List Pins.Row) (hit : Pins.Common (publish (pad p.formula)) zs) :
    ∃ks,(Pins.localRead zs).value=some ks ∧ BinarySATVerifier.accepts w
      (ClauseMatchedPairs.Syndrome.mask w p (assignment (pad p.formula) ks))=true := by
  obtain ⟨ks,ok,ready⟩:=Pins.lift _ zs hit
  rw [published_board,published_target] at ready
  exact ⟨ks,ok,ClauseMatchedPairs.Syndrome.mask_accepts w p parsed _ (by simpa using original_model _ _ ready)⟩

end PhysicalPnp.ClauseTwoTerminal.Balance
