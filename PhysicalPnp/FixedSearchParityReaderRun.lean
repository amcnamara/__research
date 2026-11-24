import PhysicalPnp.FixedSearchParityReader

/-! An executable run of the three cursors agrees with the numbered
tape machine, including on malformed words. For consistent earlier pins
the returned witness prediction is also the actual SAT decision. -/
namespace PhysicalPnp.FixedSearch.ParityReader

open Last (Snap view applyEdit)
open QuantumRawParity (Bits)
open Std.Sat (CNF)
open private shrink from PhysicalPnp.FixedSearchParityReaderMachine

def execute : ℕ → Mode → Snap → Bool
  | 0,_,_ => false
  | fuel+1,q,s => match action q (BinarySATWindows.window ∘ view s) with
    | .inl b => b
    | .inr (next,e) => execute fuel next (applyEdit s e)

private theorem execution (fuel : ℕ) (q : Mode) (s : Snap) (time : s.main.length<fuel) :
    Halts q s (execute fuel q s) := by
  induction fuel generalizing q s with
  | zero => omega
  | succ fuel ih =>
    cases act : action q (BinarySATWindows.window ∘ view s) with
    | inl b => simpa only [execute,act] using stopped act
    | inr task =>
      obtain ⟨next,e⟩ := task
      have reduces := shrink (q:=q) (q':=next) (s:=view s) (f:=Last.change e) (by simp [program,act])
      rw [Last.change_eq] at reduces
      change (applyEdit s e).main.length<s.main.length at reduces
      simpa only [execute,act] using takeStep act (ih next (applyEdit s e) (by omega))

def ordinary (x : Word) : Bool :=
  let raw := BinarySATCursors.raw x []
  execute (x.length+2) .start ⟨raw,raw,raw⟩

theorem native_ordinary (x : Word) :
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (ordinary x) := by
  let raw := BinarySATCursors.raw x []
  let s : Snap := ⟨raw,raw,raw⟩
  have enough : s.main.length<x.length+2 := by simp [s,raw,BinarySATCursors.raw]
  obtain ⟨t,run⟩ := execution (x.length+2) .start s enough
  have atStart : view s=fun _=>BinarySATCursors.raw x [] := by funext r; cases r <;> rfl
  exact within x (atStart ▸ run)

theorem ordinary_inP : InP ordinary := ⟨machine,clock,native_ordinary⟩

theorem ordinary_predicts (x : Bits n) (i : Fin (n+1)) (prior : List (Fin (n+1)×Bool)) :
    ordinary (HistoryCNF.serialize (pin ((prior.map (fun l=>[l]))++ParityWitness.core x) i false))=
      !(ParityWitness.witness x i) :=
  Control.halt.inj ((native_ordinary _).symm.trans (predicts x i prior))

private theorem earlier (prior : List (Fin d×Bool)) (v : Fin d→Bool) :
    CNF.eval v (prior.map (fun l=>[l]))=true ↔ ∀l∈prior,v l.1=l.2 := by
  induction prior with
  | nil => simp [CNF.eval]
  | cons l ls ih =>
    change (((v l.1==l.2) || false) && CNF.eval v (ls.map (fun l=>[l])))=true ↔ _
    rw [Bool.and_eq_true,ih,List.forall_mem_cons]
    simp

theorem answers_sat (x : Bits n) (i : Fin (n+1)) (prior : List (Fin (n+1)×Bool))
    (consistent : ∀l∈prior,ParityWitness.witness x l.1=l.2) :
    let z := HistoryCNF.serialize (pin ((prior.map (fun l=>[l]))++ParityWitness.core x) i false)
    ordinary z=HistoryCNF.binarySATLanguage z := by
  dsimp only
  rw [ordinary_predicts]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',HistoryCNF.binarySATLanguage_correct,HistoryCNF.serialize_sat_iff]
  simp only [pin_eval,CNF.eval_append,Bool.and_eq_true,earlier,ParityWitness.forced]
  exact ⟨fun zero=>⟨_,zero,consistent,rfl⟩,fun ⟨_,zero,_,h⟩=>h ▸ zero⟩

end PhysicalPnp.FixedSearch.ParityReader
