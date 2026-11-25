import PhysicalPnp.HistoryCNF
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Two complementary words determine a partition by first deviation.
Every forbidden pattern is anchored at the start. Changing one literal
in a terminal clause opens precisely one model. -/
namespace PhysicalPnp.AnchoredWordControl

open Std.Sat (CNF)

abbrev Bits (n : ℕ) := Fin n → Bool

inductive Row (n : ℕ) where
  | exit (rail : Bool) (index : Fin (n+2))
  | terminal (rail : Bool)
  deriving DecidableEq, Repr

def tags (n : ℕ) : List (Row n) := List.ofFn (.exit false) ++ List.ofFn (.exit true) ++ [.terminal true,.terminal false]

theorem in_tags (r : Row n) : r∈tags n := by cases r with
  | exit b i =>
    cases b
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | terminal b => cases b <;> simp [tags]

def rail (t : Bits n) (b : Bool) : Bits n := fun i => t i ^^ b

@[simp] theorem rail_false (t : Bits n) : rail t false=t := by funext i; simp [rail]

def toggle (s : Bits n) (i : Fin n) : Bits n := Function.update s i (!(s i))

def width : Row n → ℕ
  | .exit _ i => i.val+2
  | .terminal _ => n+3

def spelling (t : Bits (n+3)) (live : Bool) : Row n → Bits (n+3)
  | .exit b i => toggle (rail t b) i.succ
  | .terminal true => rail t true
  | .terminal false => if live then toggle t 1 else t

def wordClause (k : ℕ) (s : Bits d) : CNF.Clause (Fin d) := ((List.finRange d).take k).map fun i => (i,!(s i))

def row (t : Bits (n+3)) (live : Bool) (r : Row n) := wordClause (width r) (spelling t live r)

def formula (t : Bits (n+3)) (live : Bool) : CNF (Fin (n+3)) := (tags n).map (row t live)

def file (t : Bits (n+3)) (live : Bool) : Word := HistoryCNF.serialize (formula t live)

theorem mem_prefix {i : Fin d} (k : ℕ) : i∈(List.finRange d).take k ↔ i.val<k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,eq⟩
    have e := congrArg Fin.val eq
    simp only [List.getElem_finRange] at e
    exact e ▸ (lt_min_iff.mp h).1
  · intro lt
    exact ⟨i.val,lt_min lt (by simp),Fin.ext (by simp)⟩

theorem prefix_false (x s : Bits d) (k : ℕ) : (wordClause k s).eval x=false ↔ ∀i : Fin d,i.val<k → x i=s i := by
  simp only [wordClause,CNF.Clause.eval,List.any_map,List.any_eq_false,Function.comp_apply,mem_prefix]
  constructor <;> intro h i hi <;> have eq := h i hi <;> cases a:x i <;> cases b:s i <;> simp_all

def Hit (t : Bits (n+3)) (live : Bool) (x : Bits (n+3)) (r : Row n) :=
  ∀i : Fin (n+3),i.val<width r → x i=spelling t live r i

theorem row_false (t x : Bits (n+3)) (live : Bool) (r : Row n) :
    (row t live r).eval x=false ↔ Hit t live x r := prefix_false ..

theorem formula_true (t x : Bits (n+3)) (live : Bool) :
    (formula t live).eval x=true ↔ ∀r,¬Hit t live x r := by
  simp only [formula,CNF.eval,List.all_map,List.all_eq_true,Function.comp_apply,in_tags,forall_const,
    ←row_false,Bool.not_eq_false]

private theorem other_iff (a b : Bool) : a=(!b) ↔ a≠b := by cases a <;> cases b <;> decide

theorem exit_iff (t x : Bits (n+3)) (live b : Bool) (i : Fin (n+2)) :
    Hit t live x (.exit b i) ↔ (∀ j : Fin (n+3),j < i.succ → x j=rail t b j) ∧ x i.succ≠rail t b i.succ := by
  constructor
  · intro hit
    constructor
    · intro j hj
      have h := hit j (by change j.val < i.val+2; change j.val < i.val+1 at hj; omega)
      simpa [spelling,toggle,ne_of_lt hj] using h
    · have h := hit i.succ (by simp [width])
      simpa [spelling,toggle,other_iff] using h
  · rintro ⟨before,atEnd⟩ j hj
    by_cases eq : j=i.succ
    · subst j; simpa [spelling,toggle,other_iff] using atEnd
    · have lt : j < i.succ := by
        change j.val < i.val+2 at hj
        have ne : j.val≠i.succ.val := fun h => eq (Fin.ext h)
        change j.val < i.val+1
        simp only [Fin.val_succ] at ne
        omega
      simpa [spelling,toggle,eq] using before j lt

theorem terminal_iff (t x : Bits (n+3)) (b : Bool) : Hit t false x (.terminal b) ↔ x=rail t b := by
  change (∀i : Fin (n+3),i.val<n+3 → _) ↔ _
  cases b <;> simp [spelling,rail,funext_iff]

def side : Row n → Bool
  | .exit b _ => b
  | .terminal b => b

theorem starts (t x : Bits (n+3)) (r : Row n) (hit : Hit t false x r) :
    x 0=rail t (side r) 0 := by
  cases r with
  | exit b i => exact ((exit_iff ..).mp hit).1 0 (by simp)
  | terminal b => exact congrFun ((terminal_iff ..).mp hit) 0

private theorem rail_inj (t : Bits (n+3)) : Function.Injective (fun b => rail t b 0) := by
  intro b c eq; cases b <;> cases c <;> cases val:t 0 <;> simp_all [rail]

private theorem first_deviation (s x : Bits (n+3)) (first : x 0=s 0) (ne : x≠s) :
    ∃ i : Fin (n+2),(∀ j : Fin (n+3),j < i.succ → x j=s j) ∧ x i.succ≠s i.succ := by
  let bad := Finset.univ.filter (fun j => x j≠s j)
  have has : bad.Nonempty := by
    obtain ⟨j,h⟩ := Function.ne_iff.mp ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let k := bad.min' has
  have diff : x k≠s k := (Finset.mem_filter.mp (Finset.min'_mem bad has)).2
  have pos : k≠0 := fun eq => diff (eq ▸ first)
  let i := k.pred pos
  have hi : i.succ=k := Fin.succ_pred k pos
  refine ⟨i,?_,by rwa [hi]⟩
  intro j hj
  by_contra h
  have le := Finset.min'_le bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have before : j < k := by rwa [←hi]
  exact (not_le.mpr before) le

theorem covered (t x : Bits (n+3)) : ∃r,Hit t false x r := by
  let b := x 0 ^^ t 0
  have first : x 0=rail t b 0 := by cases a:x 0 <;> cases c:t 0 <;> simp [rail,b,a,c]
  by_cases same : x=rail t b
  · exact ⟨.terminal b,(terminal_iff ..).mpr same⟩
  · obtain ⟨i,h⟩ := first_deviation _ _ first same
    exact ⟨.exit b i,(exit_iff ..).mpr h⟩

theorem disjoint (t x : Bits (n+3)) {r q : Row n} (hr : Hit t false x r) (hq : Hit t false x q) : r=q := by
  have rails := rail_inj t ((starts t x r hr).symm.trans (starts t x q hq))
  cases r with
  | terminal b => cases q with
    | terminal c => exact congrArg Row.terminal rails
    | exit c j =>
      change b=c at rails
      subst c
      exact (((exit_iff ..).mp hq).2 (congrFun ((terminal_iff ..).mp hr) j.succ)).elim
  | exit b i => cases q with
    | terminal c =>
      change b=c at rails
      subst c
      exact (((exit_iff ..).mp hr).2 (congrFun ((terminal_iff ..).mp hq) i.succ)).elim
    | exit c j =>
      change b=c at rails
      subst c
      obtain ⟨before,flip⟩ := (exit_iff ..).mp hr
      obtain ⟨before',flip'⟩ := (exit_iff ..).mp hq
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (flip (before' _ (Fin.succ_lt_succ_iff.mpr lt))).elim
      · rw [eq]
      · exact (flip' (before _ (Fin.succ_lt_succ_iff.mpr gt))).elim

private theorem unchanged (t : Bits (n+3)) (r : Row n) (ne : r≠.terminal false) : spelling t true r=spelling t false r := by
  cases r with
  | exit b i => rfl
  | terminal b => cases b <;> simp_all [spelling]

theorem semantics (t x : Bits (n+3)) (live : Bool) : (formula t live).eval x=true ↔ live=true ∧ x=t := by
  rw [formula_true]
  cases live with
  | false =>
    obtain ⟨r,h⟩ := covered t x
    simp [show ¬∀q,¬Hit t false x q from fun no => no r h]
  | true =>
    simp only [true_and]
    constructor
    · intro allowed
      obtain ⟨r,hit⟩ := covered t x
      by_cases eq : r=.terminal false
      · subst r; simpa only [rail_false] using (terminal_iff ..).mp hit
      · exact (allowed r (by simpa [Hit,unchanged t r eq] using hit)).elim
    · intro same r hit
      subst x
      by_cases eq : r=.terminal false
      · subst r
        have bad := hit 1 (by simp [width])
        simp [spelling,toggle] at bad
      · have hitOld : Hit t false t r := by simpa [Hit,unchanged t r eq] using hit
        exact eq (disjoint t t hitOld ((terminal_iff ..).mpr (by simp)))

theorem raw_iff (t : Bits (n+3)) (live : Bool) : HistoryCNF.BinarySAT (file t live) ↔ live=true := by
  simp only [file,HistoryCNF.serialize_sat_iff,semantics]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨t,h,rfl⟩⟩

end PhysicalPnp.AnchoredWordControl
