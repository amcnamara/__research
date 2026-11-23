import PhysicalPnp.FiniteObservation

/-! Last-bit decision on the native contiguous tape. Reading the delimiter
is necessary on every input of every total correct decider for this language. -/
namespace PhysicalPnp.LastSymbolControl

open private scanMachine scan_prefix scan_result from PhysicalPnp.FiniteObservation

def language (x : Word) := x.getLastD false

@[simp] theorem empty : language []=false := rfl
@[simp] theorem append_bit (x : Word) (b : Bool) : language (x++[b])=b := List.getLastD_concat

private def store (_ : Fin 2) (b : Bool) : Fin 2 := if b then 1 else 0
private def read (s : Fin 2) := decide (s=1)

/-- One state for false and one for true. Each input bit overwrites the
remembered answer and advances the head. The delimiter halts the machine. -/
def verifier := scanMachine (q:=1) store read

private theorem stored (x : Word) (s : Fin 2) : read (x.foldl store s) = x.getLastD (read s) := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih =>
    simp only [List.foldl_cons,List.getLastD_cons,ih]
    cases b <;> rfl

theorem halts (x : Word) :
    (verifier.run (verifier.initial x []) (x.length+1)).control = .halt (language x) := by
  exact (scan_result (q:=1) store read x).trans (congrArg Control.halt (stored x 0))

theorem live_prefix (x : Word) (t : ℕ) (h : t≤x.length) :
    ∃ s,(verifier.run (verifier.initial x []) t).control = .live s ∧
      (verifier.run (verifier.initial x []) t).pos=(t:ℤ) := by
  have trace := scan_prefix (q:=1) store read x t h
  change verifier.run (verifier.initial x []) t = _ at trace
  rw [trace]
  exact ⟨_,rfl,rfl⟩

theorem only_halts_after (x : Word) (t : ℕ) (b : Bool) :
    (verifier.run (verifier.initial x []) t).control = .halt b ↔ x.length+1≤t ∧ language x=b := by
  constructor
  · intro hit
    by_cases early : t≤x.length
    · obtain ⟨_,same,_⟩ := live_prefix x t early
      rw [same] at hit
      contradiction
    · exact ⟨by omega,verifier.halt_unique _ (halts x) hit⟩
  · rintro ⟨time,rfl⟩
    exact verifier.halt_persists _ time (halts x)

theorem inP : InP language :=
  ⟨verifier,Polynomial.X+1,fun x=>by simpa using halts x⟩

private def Agree (M : Machine) (a b : M.Config) (n : ℕ) :=
  a.pos=b.pos ∧ a.control=b.control ∧ ∀ i : ℤ,i<n → a.tape i=b.tape i

private theorem step_agree (M : Machine) {a b : M.Config} {n : ℕ} (same : Agree M a b n) (before : a.pos<n) :
    Agree M (M.step a) (M.step b) n := by
  obtain ⟨pos,ctrl,tape⟩ := same
  have action : M.action a.control (a.tape a.pos) = M.action b.control (b.tape b.pos) := by
    rw [tape _ before,pos,ctrl]
  refine ⟨by simp only [Machine.step,action]; rw [pos],by simp only [Machine.step,action],?_⟩
  intro i hi
  by_cases atHead : i=a.pos
  · subst i
    simp only [Machine.step,action]
    rw [pos]
    simp only [Function.update_self]
  · simp only [Machine.step,action,←pos,Function.update_of_ne atHead,tape i hi]

private theorem prefix_layout (x y : Word) (i : ℤ) (h : i<x.length) :
    layout (x++y) [] i=layout x [] i := by
  by_cases neg : i<0
  · simp [layout,neg]
  · have hi : i.toNat<x.length := by omega
    simp [layout,neg,List.map_append,List.append_assoc,List.getElem?_append,hi]

/-- During its first |x| transitions a head starting at zero cannot have
read any site at or beyond the end of the common prefix x. -/
theorem prefix_control (M : Machine) (x u v : Word) (t : ℕ) (h : t≤x.length) :
    (M.run (M.initial (x++u) []) t).control=(M.run (M.initial (x++v) []) t).control := by
  have same (j : ℕ) (hj : j≤x.length) :
      Agree M (M.run (M.initial (x++u) []) j) (M.run (M.initial (x++v) []) j) x.length := by
    induction j with
    | zero =>
      exact ⟨rfl,rfl,fun i hi=>congrArg Sum.inl ((prefix_layout x u i hi).trans (prefix_layout x v i hi).symm)⟩
    | succ j ih =>
      apply step_agree M (ih (by omega))
      have range := (M.head_range (M.initial (x++u) []) j).2
      change _≤0+(j:ℤ) at range
      omega
  exact (same t h).2.1

/-- Even with the length fixed externally, inputs differing in the last bit
have identical machine controls until that bit could have been read. -/
theorem last_pair (M : Machine) (x : Word) (t : ℕ) (h : t≤x.length) :
    (M.run (M.initial (x++[false]) []) t).control=(M.run (M.initial (x++[true]) []) t).control :=
  prefix_control M x [false] [true] t h

/-- A decider that works on every raw word must also distinguish x from
x extended by the opposite of its last bit. This proves the exact lower
bound on every individual word, even with arbitrary input-dependent times. -/
theorem decision_latency (M : Machine)
    (correct : ∀ y : Word,∃ u,(M.run (M.initial y []) u).control=.halt (language y))
    (x : Word) (t : ℕ) (b : Bool) (halted : (M.run (M.initial x []) t).control=.halt b) : x.length+1≤t := by
  by_contra! fast
  have collision := prefix_control M x [] [!(language x)] t (by omega)
  simp only [List.append_nil] at collision
  obtain ⟨u,hu⟩ := correct x
  obtain ⟨v,hv⟩ := correct (x++[!(language x)])
  have actual := M.halt_unique _ hu halted
  have other := M.halt_unique _ hv (collision.symm.trans halted)
  rw [append_bit,actual] at other
  cases b <;> contradiction

end PhysicalPnp.LastSymbolControl
