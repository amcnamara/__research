import PhysicalPnp.ClauseSyndromeThinLabelsDependence
import PhysicalPnp.ClauseSyndromeAvoid

/-! Run the metered Gaussian decoder on the original support, then scatter its
answer back to the public labels. This preserves the measured signal and all
previously satisfied upper exclusions on label use. -/
namespace PhysicalPnp.ClauseSyndrome.ThinLabels

open scoped symmDiff
open Independent (head tail mix Free)
open Fiber (prependBit)

/-- Read one compressed coefficient only at an originally active position. -/
def expand : (k : ℕ)→Signal k→List Bool→Signal k
  | 0,_,_=>∅
  | k+1,u,bs=>
    if head u then
      match bs with
      | []=>∅
      | b::rest=>prependBit b (expand k (tail u) rest)
    else prependBit false (expand k (tail u) bs)

private theorem expand_subset (k : ℕ) (u : Signal k) (bs : List Bool) : expand k u bs⊆u := by
  induction k generalizing bs with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    cases h : head u
    · simp [expand,h,subset_split,ih]
    · cases bs with
      | nil => simp [expand,h]
      | cons b bs =>
        rw [expand,if_pos h,subset_split]
        simp [h,ih]

@[simp] private theorem columns_empty (xs : List (Signal r)) : columnsOn xs ∅=[] := by
  induction xs <;> simp_all [columnsOn]

private theorem expand_columns (xs : List (Signal r)) (u : Signal xs.length) (bs : List Bool) :
    columnsOn xs (expand xs.length u bs)=Transversal.retained (columnsOn xs u) bs := by
  induction xs generalizing bs with
  | nil => simp [columnsOn,Transversal.retained]
  | cons a xs ih =>
    cases h : head u with
    | false => simp [expand,columnsOn,h,ih]
    | true =>
      cases bs with
      | nil => simp [expand,columnsOn,h,Transversal.retained]
      | cons b bs => cases b <;> simp [expand,columnsOn,h,Transversal.retained,ih]

private theorem expand_read (xs : List (Signal r)) (u : Signal xs.length) (bs : List Bool) (t : Signal r)
    (hit : Rails.bitReading (columnsOn xs u) bs=some t) : mix xs (expand xs.length u bs)=t := by
  induction xs generalizing bs t with
  | nil =>
    cases bs <;> simp_all [columnsOn,Rails.bitReading,mix]
  | cons a xs ih =>
    cases h : head u with
    | false =>
      simp only [columnsOn,h,Bool.false_eq_true,if_false] at hit
      simpa [expand,h,mix] using ih (tail u) bs t hit
    | true =>
      cases bs with
      | nil => simp [columnsOn,h,Rails.bitReading] at hit
      | cons b bs =>
        simp only [columnsOn,h,if_pos rfl,Rails.bitReading] at hit
        obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
        simp [expand,h,mix,ih _ _ _ ok]

/-- Materialize the restricted columns once; the Gaussian report counts its
membership tests and individual pivot reductions of finite signals. -/
def report (xs : List (Signal r)) (u : Signal xs.length) : Independent.Meter (Signal xs.length) :=
  let restricted := columnsOn xs u
  let result := Independent.chooseWork restricted (mix xs u)
  ⟨expand xs.length u (result.value.getD []),result.tests,result.updates⟩

def normalize (xs : List (Signal r)) (u : Signal xs.length) := (report xs u).value

theorem subset (xs : List (Signal r)) (u : Signal xs.length) : normalize xs u⊆u := expand_subset ..

theorem normal_spec (xs : List (Signal r)) (u : Signal xs.length) :
    mix xs (normalize xs u)=mix xs u ∧ NoZero xs (normalize xs u) := by
  let ys := columnsOn xs u
  let t := mix xs u
  have inside : t∈span ys := (range_on xs u t).mpr ⟨u,fun _ h=>h,rfl⟩
  obtain ⟨bs,found⟩ := Option.isSome_iff_exists.mp ((Rails.possible ys t).mpr inside)
  have word : (Independent.chooseWork ys t).value=some bs := (Independent.choose_budget ys t).1.trans found
  have chosen : normalize xs u=expand xs.length u bs := by
    change expand xs.length u ((Independent.chooseWork ys t).value.getD [])=_
    rw [word]; rfl
  rw [chosen]
  refine ⟨expand_read xs u bs t (Rails.bits_sound ys t bs found),(free_iff ..).mp ?_⟩
  rw [expand_columns]
  exact Transversal.chosen_free ys t bs found

theorem same (xs : List (Signal r)) (u : Signal xs.length) :
    mix xs (normalize xs u)=mix xs u := (normal_spec xs u).1

theorem no_zero (xs : List (Signal r)) (u v : Signal xs.length)
    (inside : v⊆normalize xs u) (zero : mix xs v=∅) : v=∅ := (normal_spec xs u).2 v inside zero

theorem avoids (xs : List (Signal r)) (u C : Signal xs.length) (dependent : dependentBlock xs C=true) :
    ¬C⊆normalize xs u := by
  obtain ⟨v,s,nonempty,zero⟩ := (dependent_iff xs C).mp dependent
  exact fun contains=>nonempty (no_zero xs u v (s.trans contains) zero)

def remaining (xs : List (Signal r)) (bad : List (Signal xs.length)) :=
  bad.filter (fun C=> !dependentBlock xs C)

/-- A word found by the relaxed forbidden-list search gives an explicit
solution for the complete original list. -/
theorem restore_valid (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r)
    (u : Signal xs.length) (ok : Avoid.Valid xs (remaining xs bad) t u) :
    Avoid.Valid xs bad t (normalize xs u) := by
  refine ⟨(same xs u).trans ok.1,?_⟩
  intro C mem
  cases d : dependentBlock xs C
  · have kept : C∈remaining xs bad := List.mem_filter.mpr ⟨mem,by simp [d]⟩
    exact fun h=>ok.2 C kept (h.trans (subset xs u))
  · exact avoids xs u C d

theorem filter_iff (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (∃u,Avoid.Valid xs (remaining xs bad) t u) ↔ ∃u,Avoid.Valid xs bad t u := by
  constructor
  · rintro ⟨u,ok⟩; exact ⟨_,restore_valid xs bad t u ok⟩
  · rintro ⟨u,hit,safe⟩
    exact ⟨u,hit,fun C mem=>safe C (List.mem_filter.mp mem).1⟩

/-- Invoke the public forbidden-set solver on the surviving blocks. The
returned coefficient support satisfies the full list, including removed blocks. -/
def solve (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :=
  (Avoid.solve xs (remaining xs bad) t).map (normalize xs)

theorem sound (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r)
    (w : Signal xs.length) (hit : solve xs bad t=some w) : Avoid.Valid xs bad t w := by
  obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact restore_valid xs bad t u (Avoid.sound xs _ t u ok)

theorem solve_iff (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (solve xs bad t).isSome=true ↔ ∃u,Avoid.Valid xs bad t u := by
  have effect : (solve xs bad t).isSome=(Avoid.solve xs (remaining xs bad) t).isSome := by
    unfold solve
    cases Avoid.solve xs (remaining xs bad) t <;> rfl
  rw [effect,Avoid.complete,filter_iff]

/-- The input-column restriction, computation of the original reading, and
output scatter each descend through at most xs.length positions. Each call
to tail filters at most that many indices. The counters below charge the
additional Gaussian membership queries and finite-signal pivot reductions. -/
theorem budgets (xs : List (Signal r)) (u : Signal xs.length) :
    (report xs u).tests=u.card ∧ (report xs u).updates≤u.card^3 ∧
    (Independent.checkWork (columnsOn xs u)).tests≤u.card ∧
    (Independent.checkWork (columnsOn xs u)).updates≤u.card^3 := by
  have a := (Independent.choose_budget (columnsOn xs u) (mix xs u)).2
  have b := (Independent.check_budget (columnsOn xs u)).2
  simpa only [report,columns_length] using And.intro a.1 (And.intro a.2 b)

end PhysicalPnp.ClauseSyndrome.ThinLabels
