import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.FixedSearchDotCrossingPartition

/-! Deterministic single-head traffic across the physical boundary between the
two row blocks of a graph file. Every input and its bitwise complement give
a tour. If two such runs have the same crossing controls, the two reciprocal
splices also give tours, forcing the two inputs to agree in every coordinate. -/
namespace PhysicalPnp.TourSwitchLaneCrossings

open FixedSearch
open FixedSearch.Crossing (alphabet record)
open TourSwitchLaneIndex (Bits sender receiver)

def input (x y : Bits m) : Word := TourSwitchLaneChannel.file (sender x) (receiver y)

def cut (m : ℕ) : ℕ := 2*(3*(m+1))^2

def complement (x : Bits m) : Bits m := fun i=> !(x i)

def verdict (x y : Bits m) : Bool := decide (∀ i, x i=true → y i=false)

theorem verdict_iff (x y : Bits m) : verdict x y=true ↔
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(3*(m+1))) (input x y)) :=
  decide_eq_true_iff.trans (TourSwitchLaneIndex.raw_disjoint x y).symm

@[simp] theorem yes (x : Bits m) : verdict x (complement x)=true := by
  apply decide_eq_true
  intro i hx
  simp [complement,hx]

theorem separated (M : Machine) (m : ℕ) : DotCrossing.Separated M (cut m) (input (m:=m)) :=
  DotCrossing.split M (fun x=>TourSwitchLaneChannel.half 0 (sender x))
    (fun y=>TourSwitchLaneChannel.half 1 (receiver y)) (cut m) (by unfold cut; positivity)
    (fun x => TourSwitchLaneChannel.half_length 0 (sender x))

/-- Halting times can depend on both halves. Only files in the embedded family
are specified. -/
def Correct (M : Machine) (time : Bits m→Bits m→ℕ) : Prop :=
  ∀ x y, (M.run (M.initial (input x y) []) (time x y)).control=.halt (verdict x y)

theorem correct_iff (M : Machine) (time : Bits m→Bits m→ℕ) :
    Correct M time ↔ ∀ x y, ∃ b,
      (M.run (M.initial (input x y) []) (time x y)).control=.halt b ∧
      (b=true ↔ TourSwitchRawBranch.Hamiltonian
        (TourSwitchParse.matrix (2*(3*(m+1))) (input x y))) := by
  constructor
  · intro good x y
    exact ⟨_,good x y,verdict_iff x y⟩
  · intro good x y
    obtain ⟨b,halt,spec⟩ := good x y
    have same : b=verdict x y := Bool.eq_iff_iff.mpr (spec.trans (verdict_iff x y).symm)
    exact same ▸ halt

/-- The ordered list of arriving finite controls on an actual accepting run.
The final answer is already determined by the complementary word pair. -/
def history (M : Machine) (time : Bits m→Bits m→ℕ) (x : Bits m) : List (Control M.extraStates) :=
  record M (cut m) (M.initial (input x (complement x)) []) (time x (complement x))

private theorem included {x y : Bits m} (h : verdict x (complement y)=true) (i) :
    x i=true → y i=true := by
  intro on
  have left := of_decide_eq_true h i on
  simpa only [complement,Bool.not_eq_false'] using left

/-- Any physical cut separating two independent inputs obeys this restriction.
It also applies to cuts away from the exact join if a public padding interval
separates the inputs. -/
theorem history_injective_at (M : Machine) (j : ℤ) (file : Bits m→Bits m→Word)
    (sep : DotCrossing.Separated M j file) (time : Bits m→Bits m→ℕ)
    (halts : ∀ x y, (M.run (M.initial (file x y) []) (time x y)).control=.halt (verdict x y)) :
    Function.Injective (fun x=>record M j (M.initial (file x (complement x)) []) (time x (complement x))) := by
  let v := DotCrossing.trace M j file time verdict
  have diagonal (x : Bits m) : v x (complement x)=
      (record M j (M.initial (file x (complement x)) []) (time x (complement x)),true) := by
    simp [v,DotCrossing.trace]
  intro x y eq
  have same : v x (complement x)=v y (complement y) := by
    rw [diagonal,diagonal]
    exact Prod.ext eq rfl
  have mix {a b : Bits m} (h : v a (complement a)=v b (complement b)) :
      verdict a (complement b)=true := by
    have splice := DotCrossing.fiber_rectangle M j file sep time verdict halts h
    exact (congrArg Prod.snd splice).trans (yes a)
  have xy := included (mix same)
  have yx := included (mix same.symm)
  exact funext fun i => Bool.eq_iff_iff.mpr ⟨xy i,yx i⟩

theorem history_injective (M : Machine) (time : Bits m→Bits m→ℕ) (halts : Correct M time) :
    Function.Injective (history M time) := history_injective_at M (cut m) input (separated M m) time halts

/-- None is reserved for unused positions beyond the last crossing. -/
def padded {α : Type*} (C : ℕ) (xs : List α) (j : Fin C) : Option α := xs[j.val]?

def shortInputs (M : Machine) (time : Bits m→Bits m→ℕ) (C : ℕ) : Finset (Bits m) :=
  Finset.univ.filter (fun x => (history M time x).length≤C)

theorem short_count_at (M : Machine) (j : ℤ) (file : Bits m→Bits m→Word)
    (sep : DotCrossing.Separated M j file) (time : Bits m→Bits m→ℕ)
    (halts : ∀ x y, (M.run (M.initial (file x y) []) (time x y)).control=.halt (verdict x y))
    (C : ℕ) : (Finset.univ.filter (fun x : Bits m =>
      (record M j (M.initial (file x (complement x)) []) (time x (complement x))).length≤C)).card ≤
      (alphabet M)^C := by
  let log (x : Bits m) := record M j (M.initial (file x (complement x)) []) (time x (complement x))
  let short := Finset.univ.filter (fun x=> (log x).length≤C)
  let pack (v : ↥short) := padded C (log v.val)
  have inj : Function.Injective pack := by
    intro a b eq
    apply Subtype.ext
    apply history_injective_at M j file sep time halts
    change log a.val=log b.val
    apply List.ext_getElem?
    intro j
    by_cases inside : j<C
    · exact congrFun eq ⟨j,inside⟩
    · have l := (Finset.mem_filter.mp a.property).2
      have r := (Finset.mem_filter.mp b.property).2
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,alphabet]
    using Fintype.card_le_of_injective pack inj

theorem short_count (M : Machine) (time : Bits m→Bits m→ℕ) (halts : Correct M time) (C : ℕ) :
    (shortInputs M time C).card ≤ (alphabet M)^C :=
  short_count_at M (cut m) input (separated M m) time halts C

/-- A traffic bound is needed only on the complementary YES pairs. All
other stopping times and numbers of crossings can vary without a bound. -/
theorem capacity (M : Machine) (time : Bits m→Bits m→ℕ) (halts : Correct M time) (C : ℕ)
    (cap : ∀ x, (history M time x).length≤C) : 2^(m+1) ≤ (alphabet M)^C := by
  have all : shortInputs M time C=Finset.univ := Finset.filter_true_of_mem (fun x _=>cap x)
  have count := short_count M time halts C
  simpa only [all,Finset.card_univ,Fintype.card_pi_const,Fintype.card_bool] using count

theorem long_run (M : Machine) (time : Bits m→Bits m→ℕ) (halts : Correct M time) (C : ℕ)
    (tooFew : (alphabet M)^C < 2^(m+1)) : ∃ x, C<(history M time x).length := by
  by_contra! cap
  exact (not_le.mpr tooFew) (capacity M time halts C cap)

/-- The same physical input exceeds the threshold at every time when its
correct answer has already halted, without supplying a uniform clock. -/
theorem unavoidable (M : Machine) (m C : ℕ)
    (decides : ∀ x y : Bits m, ∃ t, (M.run (M.initial (input x y) []) t).control=.halt (verdict x y))
    (tooFew : (alphabet M)^C < 2^(m+1)) :
    ∃ x : Bits m, ∀ t, (M.run (M.initial (input x (complement x)) []) t).control=.halt true →
      C<(record M (cut m) (M.initial (input x (complement x)) []) t).length := by
  classical
  choose time correct using decides
  obtain ⟨x,h⟩ := long_run M time correct C tooFew
  refine ⟨x,fun t halt => ?_⟩
  have stable := DotCrossing.record_stable M (cut m) _ (correct x (complement x)) halt
  simpa only [history,stable] using h

end PhysicalPnp.TourSwitchLaneCrossings
