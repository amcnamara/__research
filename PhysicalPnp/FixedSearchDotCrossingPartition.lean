import PhysicalPnp.FixedSearchDotCrossingTrace
import PhysicalPnp.FixedSearchCrossingBound

/-! Rectangles from a real single-head machine on separated data. The
label contains arriving controls in order and the one halting answer.
No clock reading or duration is exposed to the observer. -/
namespace PhysicalPnp.FixedSearch.DotCrossing

open Crossing (side splice record alphabet)
open private early late from PhysicalPnp.FixedSearchCrossingFiles

def Separated (M : Machine) (cut : ℤ) (input : A→B→Word) : Prop :=
  ∀a b c d,splice M cut (side cut 0) (M.initial (input a b) []) (M.initial (input c d) [])=
    M.initial (input a d) []

theorem split (M : Machine) (left : A→Word) (right : B→Word) (width : ℕ)
    (positive : 0<width) (len : ∀a,(left a).length=width) :
    Separated M width (fun a b=>left a++right b) := by
  intro a b c d
  have west : side width 0=false := decide_eq_false (by omega)
  simp only [west,splice,Machine.initial,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases h : i<width
  · simp only [side,not_le.mpr h,decide_false,if_true,Sum.inl.injEq]
    exact early _ _ _ (by rw [len]; exact h)
  · simp only [side,not_lt.mp h,decide_true,Bool.true_eq_false,if_false,Sum.inl.injEq]
    exact late _ _ _ ((len c).trans (len a).symm) (by rw [len]; exact not_lt.mp h)

abbrev View (M : Machine) := List (Control M.extraStates) × Bool

def trace (M : Machine) (cut : ℤ) (input : A→B→Word)
    (time : A→B→ℕ) (out : A→B→Bool) (a : A) (b : B) : View M :=
  (record M cut (M.initial (input a b) []) (time a b),out a b)

/-- Equality of labels forces equality on a mixed pair. All stopping
times are allowed to depend arbitrarily on both inputs. -/
theorem fiber_rectangle (M : Machine) (cut : ℤ) (input : A→B→Word) (separate : Separated M cut input)
    (time : A→B→ℕ) (out : A→B→Bool)
    (halts : ∀a b,(M.run (M.initial (input a b) []) (time a b)).control=.halt (out a b)) {a b c d}
    (same : trace M cut input time out a b=trace M cut input time out c d) :
    trace M cut input time out a d=trace M cut input time out a b := by
  have ans : out a b=out c d := congrArg Prod.snd same
  obtain ⟨t,halt,history⟩ := splice_record M cut (M.initial (input a b) []) (M.initial (input c d) [])
    (time a b) (time c d) (out a b) rfl (halts a b) (ans ▸ halts c d) (congrArg Prod.fst same)
  change (M.run (splice M cut (side cut 0) _ _) t).control=_ at halt
  change record M cut (splice M cut (side cut 0) _ _) t=_ at history
  rw [separate a b c d] at halt history
  exact Prod.ext ((record_stable M cut _ (halts a d) halt).trans history) (M.halt_unique _ (halts a d) halt)

abbrev Label (M : Machine) (k : ℕ) := (Fin k→Option (Control M.extraStates)) × Bool

def pack {M : Machine} (k : ℕ) (v : View M) : Label M k :=
  (fun i=>v.1[i.val]?,v.2)

theorem label_count (M : Machine) (k : ℕ) : Fintype.card (Label M k)=2*(alphabet M)^k := by
  simp [Label,alphabet,Fintype.card_fun,Nat.mul_comm]

private theorem recover {M : Machine} (cap : ℕ) {u v : View M}
    (hu : u.1.length≤cap) (hv : v.1.length≤cap) (agree : pack cap u=pack cap v) : u=v := by
  have flag : u.2=v.2 := congrArg (fun z : Label M cap=>z.2) agree
  apply Prod.ext _ flag
  apply List.ext_getElem?
  intro j
  by_cases low : j<cap
  · exact congrFun (congrArg (fun z : Label M cap=>z.1) agree) ⟨j,low⟩
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem bounded_rectangle (M : Machine) (cut : ℤ) (input : A→B→Word) (separate : Separated M cut input)
    (time : A→B→ℕ) (out : A→B→Bool)
    (halts : ∀a b,(M.run (M.initial (input a b) []) (time a b)).control=.halt (out a b))
    (k : ℕ) (traffic : ∀a b,(trace M cut input time out a b).1.length≤k) {a b c d}
    (same : pack k (trace M cut input time out a b)=pack k (trace M cut input time out c d)) :
    pack k (trace M cut input time out a d)=pack k (trace M cut input time out a b) :=
  congrArg (pack k) (fiber_rectangle M cut input separate time out halts
    (recover k (traffic a b) (traffic c d) same))

/-- The individual bounded-record fibers are rectangles even if some
other inputs cross the cut arbitrarily many times. -/
def short {M : Machine} (k : ℕ) (v : View M) : Option (Label M k) :=
  if v.1.length≤k then some (pack k v) else none

theorem short_rectangle (M : Machine) (cut : ℤ) (input : A→B→Word) (separate : Separated M cut input)
    (time : A→B→ℕ) (out : A→B→Bool)
    (halts : ∀a b,(M.run (M.initial (input a b) []) (time a b)).control=.halt (out a b))
    (k : ℕ) {a b c d} {z : Label M k} (ab : short k (trace M cut input time out a b)=some z)
    (cd : short k (trace M cut input time out c d)=some z) :
    short k (trace M cut input time out a d)=some z := by
  have get {v : View M} (h : short k v=some z) : v.1.length≤k ∧ pack k v=z := by
    by_cases bound : v.1.length≤k
    · exact ⟨bound,by simpa only [short,if_pos bound,Option.some.injEq] using h⟩
    · simp [short,bound] at h
  obtain ⟨la,eq⟩ := get ab
  obtain ⟨lc,ec⟩ := get cd
  have mixed := fiber_rectangle M cut input separate time out halts (recover k la lc (eq.trans ec.symm))
  rwa [mixed]

end PhysicalPnp.FixedSearch.DotCrossing
