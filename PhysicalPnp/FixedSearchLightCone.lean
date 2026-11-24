import PhysicalPnp.FixedSearchRace
import PhysicalPnp.LastSymbolMachine

/-! A time-limited candidate sees only a prefix of each pinned query.
The same prefix remains hidden behind any common list of earlier unit choices. -/
namespace PhysicalPnp.FixedSearch

open Std.Sat
open private prefix_layout from PhysicalPnp.LastSymbolMachine
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

namespace Program

theorem head_right (tab : Table) (x : Word) (t : ℕ) : (run tab x t).pos ≤ (t : ℤ) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    let s := run tab x t
    have old : s.pos ≤ (t : ℤ) := ih
    change (step tab x s).pos ≤ _
    cases h : s.pc with
    | zero => simp [step,h]; omega
    | succ j =>
      cases j with
      | zero => simp [step,h]; omega
      | succ j =>
        let a := lookup tab j (readCell x s.pos s.writes)
        have move : a.move.offset ≤ 1 := by cases a.move <;> decide
        simp only [step,h]
        change s.pos + a.move.offset ≤ _
        omega

private theorem read_prefix (p a b : Word) (i : ℤ) (before : i < p.length) (w : List (ℤ × ℕ)) :
    readCell (p++a) i w = readCell (p++b) i w := by
  induction w with
  | nil => simp only [readCell,prefix_layout p a i before,prefix_layout p b i before]
  | cons js w ih => simp [readCell,ih]

theorem run_prefix (tab : Table) (p a b : Word) (t : ℕ) (within : t ≤ p.length) :
    run tab (p++a) t = run tab (p++b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih (by omega)]
    let s := run tab (p++b) t
    have h := head_right tab (p++b) t
    have before : s.pos < p.length := by dsimp [s]; omega
    change step tab (p++a) s = step tab (p++b) s
    simp only [step,read_prefix p a b s.pos before]

theorem answer_prefix (tab : Table) (p a b : Word) (u : ℕ) (within : u ≤ p.length) :
    answer tab u (p++a) = answer tab u (p++b) :=
  congrArg (fun s => s.pc == 1) (run_prefix tab p a b u within)

end Program

def commonBits (F : CNF (Fin d)) : Word :=
  F.flatMap fun c => true :: frame emitLiteral (c.relabel Fin.val)

theorem serialize_append (F G : CNF (Fin d)) :
    HistoryCNF.serialize (F++G) = commonBits F ++ HistoryCNF.serialize G := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change true :: (frame emitLiteral (c.relabel Fin.val) ++ HistoryCNF.serialize (cs++G)) = _
    simp only [ih,commonBits,List.flatMap_cons,List.cons_append,List.append_assoc]

theorem prefix_size (F : CNF (Fin d)) : F.length ≤ (commonBits F).length := by
  induction F with
  | nil => exact le_rfl
  | cons c cs ih =>
    change cs.length+1 ≤ (true :: (frame emitLiteral (c.relabel Fin.val) ++ commonBits cs)).length
    simp only [List.length_cons,List.length_append]
    omega

theorem choices_suffix (tab : Program.Table) (u : ℕ) (F A B : CNF (Fin d)) (is : List (Fin d))
    (hidden : u ≤ (commonBits F).length) :
    (choose (Program.answer tab u) (F++A) is).bits = (choose (Program.answer tab u) (F++B) is).bits := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih =>
    have longer (b : Bool) : u ≤ (commonBits (pin F i b)).length := by
      change u ≤ (true :: (frame emitLiteral (CNF.Clause.relabel Fin.val [(i,b)]) ++ commonBits F)).length
      simp only [List.length_cons,List.length_append]
      omega
    have q (X : CNF (Fin d)) : HistoryCNF.serialize (pin (F++X) i false) =
        commonBits (pin F i false) ++ HistoryCNF.serialize X := serialize_append (pin F i false) X
    have seen := Program.answer_prefix tab (commonBits (pin F i false))
      (HistoryCNF.serialize A) (HistoryCNF.serialize B) u (longer false)
    rw [←q A,←q B] at seen
    simp only [choose,seen,List.cons.injEq,true_and]
    exact ih _ (longer _)

end PhysicalPnp.FixedSearch
