import PhysicalPnp.EqualityChainCut
import PhysicalPnp.LastSymbolMachine

/-! On each promised equality-chain pair, eight actual one-head transitions
are both sufficient and necessary for the existence of a negative physical
cut. The total decision language used off the promise reads tape square 7. -/

namespace PhysicalPnp.EqualityChainNative

open EqualityChainCut (raw)
open private spelling from PhysicalPnp.EqualityChainCut

private def bit : Mark → Bool
  | .bit b => b
  | _ => false

def eighth (x : Word) := bit (layout x [] 7)

def machine : Machine where
  extraStates := 7
  workSymbols := 0
  transition q s := if h : q.val+1<8 then ⟨.right,.live ⟨q.val+1,h⟩,s⟩ else
    ⟨.stay,.halt (match s with | .inl m => bit m | .inr j => j.elim0),s⟩

theorem eight (x : Word) : (machine.run (machine.initial x []) 8).control=.halt (eighth x) := rfl

theorem inP : InP eighth := ⟨machine,8,fun x => by simpa using eight x⟩

def header : Word := [true,true,true,false,false,true,true]

private theorem tails (n : ℕ) (b : Bool) : ∃ tail, raw n b = header ++ (b::tail) := by
  obtain ⟨tail,h⟩ := spelling n b
  exact ⟨_,h⟩

theorem answer (n : ℕ) (b : Bool) : eighth (raw n b)=b := by
  obtain ⟨tail,h⟩ := tails n b
  rw [h]
  rfl

theorem cut (n : ℕ) (b : Bool) : eighth (raw n b)=true ↔
    ∃ mask, IsingImprovement.weight (WarmEqualityChain.formula n b) mask < 0 := by
  rw [show eighth (raw n b) = EqualityChainCut.endpoint (raw n b)
    from (answer n b).trans (EqualityChainCut.endpoint_raw n b).symm]
  exact EqualityChainCut.endpoint_decides n b

/-- Either early halt would be reproduced on the opposite input before the
two tapes could have affected the computation differently. -/
theorem necessary (M : Machine) (n t₀ t₁ : ℕ)
    (no : (M.run (M.initial (raw n false) []) t₀).control=.halt false)
    (yes : (M.run (M.initial (raw n true) []) t₁).control=.halt true) :
    8≤t₀ ∧ 8≤t₁ := by
  obtain ⟨u,hu⟩ := tails n false
  obtain ⟨v,hv⟩ := tails n true
  rw [hu] at no
  rw [hv] at yes
  have same (t : ℕ) (short : t<8) := LastSymbolControl.prefix_control M header (false::u) (true::v) t
    (show t≤header.length by change t≤7; omega)
  constructor
  · by_contra! early
    have impossible := M.halt_unique _ ((same t₀ early).symm.trans no) yes
    contradiction
  · by_contra! early
    have impossible := M.halt_unique _ no ((same t₁ early).trans yes)
    contradiction

theorem pair_time (n t : ℕ) : (∃ M : Machine, ∀ b : Bool,
    (M.run (M.initial (raw n b) []) t).control=.halt b) ↔ 8≤t := by
  constructor
  · rintro ⟨M,done⟩
    exact (necessary M n t t (done false) (done true)).1
  · intro budget
    exact ⟨machine,fun b => machine.halt_persists _ budget ((eight _).trans (congrArg Control.halt (answer n b)))⟩

end PhysicalPnp.EqualityChainNative
