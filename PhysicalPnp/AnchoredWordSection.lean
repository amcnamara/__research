import PhysicalPnp.AnchoredWord
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Fixing one bit of a history preserves the anchored forbidden-word
representation. A rule that reads this bit is discarded if it disagrees
and loses precisely one letter if it agrees. Endpoints count bits read. -/

namespace PhysicalPnp.AnchoredWord.Section

/-- Restrict one rule to histories with the value `b` at zero-based position
`i`. A pattern longer than its endpoint cannot occur on any history. -/
def rule (i : ℕ) (b : Bool) (p : Ban) : Option Ban :=
  if p.pattern.length ≤ p.stop then
    if p.stop ≤ i then some p
    else
      let start := p.stop-p.pattern.length
      if i < start then some ⟨p.stop-1,p.pattern⟩
      else if p.pattern[i-start]? = some b then some ⟨p.stop-1,p.pattern.eraseIdx (i-start)⟩
      else none
  else none

def rules (i : ℕ) (b : Bool) (rs : List Ban) : List Ban := rs.filterMap (rule i b)

theorem length_le (i : ℕ) (b : Bool) (rs : List Ban) : (rules i b rs).length ≤ rs.length :=
  List.length_filterMap_le ..

private def Reads (lo : ℕ) (pat w : List Bool) : Prop :=
  ∀j<pat.length, pat[j]? = w[lo+j]?

private theorem fits_window (end_ : ℕ) (pat w : List Bool) :
    Fits ⟨end_,pat⟩ w ↔
      pat.length ≤ end_ ∧ end_ ≤ w.length ∧ Reads (end_-pat.length) pat w := by
  change (end_≤w.length ∧ pat <:+ w.take end_) ↔ _
  constructor
  · rintro ⟨due,hit⟩
    have len : pat.length≤end_ := by
      simpa [List.length_take,Nat.min_eq_left due] using hit.length_le
    have eq := List.suffix_iff_eq_drop.mp hit
    simp only [List.length_take,Nat.min_eq_left due] at eq
    refine ⟨len,due,fun j hj=>?_⟩
    have val := congrArg (fun a : List Bool=>a[j]?) eq
    simpa only [List.getElem?_drop,List.getElem?_take_of_lt (by omega : end_-pat.length+j<end_)] using val
  · rintro ⟨len,due,reads⟩
    refine ⟨due,List.suffix_iff_eq_drop.mpr ?_⟩
    simp only [List.length_take,Nat.min_eq_left due]
    have size : ((w.take end_).drop (end_-pat.length)).length = pat.length := by
      simp only [List.length_drop,List.length_take,Nat.min_eq_left due]; omega
    apply List.ext_getElem?
    intro j
    by_cases hj : j<pat.length
    · rw [List.getElem?_drop,List.getElem?_take_of_lt (by omega : end_-pat.length+j<end_)]
      exact reads j hj
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

private theorem before (i lo : ℕ) (b : Bool) (pat w : List Bool) (outside : lo+pat.length≤ i) :
    Reads lo pat (w.insertIdx i b) ↔ Reads lo pat w := by
  unfold Reads
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [List.getElem?_insertIdx_of_lt (by omega : lo+j< i)]

private theorem after (i lo : ℕ) (b : Bool) (pat w : List Bool) (outside : i<lo) :
    Reads lo pat (w.insertIdx i b) ↔ Reads (lo-1) pat w := by
  unfold Reads
  apply forall_congr'; intro j
  apply forall_congr'; intro _
  rw [List.getElem?_insertIdx_of_gt (by omega : i<lo+j),show lo+j-1=lo-1+j by omega]

private theorem crossing (i lo : ℕ) (b : Bool) (pat w : List Bool) (hi : i≤w.length)
    (left : lo≤ i) (right : i<lo+pat.length) :
    Reads lo pat (w.insertIdx i b) ↔ pat[i-lo]?=some b ∧ Reads lo (pat.eraseIdx (i-lo)) w := by
  let k := i-lo
  have size : (pat.eraseIdx k).length=pat.length-1 := List.length_eraseIdx_of_lt (by dsimp [k]; omega)
  have atPin : lo+k=i := Nat.add_sub_of_le left
  change _ ↔ pat[k]?=some b ∧ Reads lo (pat.eraseIdx k) w
  constructor
  · intro reads
    constructor
    · simpa only [atPin,List.getElem?_insertIdx_self,if_pos hi] using reads k (by omega)
    · intro j hj
      by_cases small : j<k
      · rw [List.getElem?_eraseIdx_of_lt small]
        simpa only [List.getElem?_insertIdx_of_lt (by omega : lo+j< i)] using reads j (by omega)
      · rw [List.getElem?_eraseIdx_of_ge (by omega : k≤j)]
        simpa only [List.getElem?_insertIdx_of_gt (by omega : i<lo+(j+1)),
          show lo+(j+1)-1=lo+j by omega] using reads (j+1) (by omega)
  · rintro ⟨bit,reads⟩ j hj
    rcases lt_trichotomy j k with small|eq|large
    · rw [List.getElem?_insertIdx_of_lt (by omega : lo+j< i)]
      simpa only [List.getElem?_eraseIdx_of_lt small] using reads j (by omega)
    · subst j; simpa only [atPin,List.getElem?_insertIdx_self,if_pos hi] using bit
    · rw [List.getElem?_insertIdx_of_gt (by omega : i<lo+j)]
      simpa only [List.getElem?_eraseIdx_of_ge (by omega : k≤j-1),
        show j-1+1=j by omega,show lo+(j-1)=lo+j-1 by omega] using reads (j-1) (by omega)

/-- Match semantics for one rule, including empty patterns, stop zero,
stops outside the history and patterns extending before the origin. -/
theorem rule_fits (i : ℕ) (b : Bool) (p : Ban) (w : List Bool) (hi : i≤w.length) :
    Fits p (w.insertIdx i b) ↔ ∃q,rule i b p=some q ∧ Fits q w := by
  rcases p with ⟨stop,pat⟩
  have longer := List.length_insertIdx_of_le_length (a:=b) hi
  by_cases len : pat.length≤stop
  · by_cases early : stop≤ i
    · have image : rule i b ⟨stop,pat⟩=some ⟨stop,pat⟩ := by simp [rule,len,early]
      rw [image]
      simp only [Option.some.injEq,exists_eq_left']
      simp only [fits_window,len,true_and,longer,before i _ b pat w (by omega : stop-pat.length+pat.length≤ i)]
      have due : stop≤w.length := by omega
      simp [due,show stop≤w.length+1 by omega]
    · by_cases later : i<stop-pat.length
      · have image : rule i b ⟨stop,pat⟩=some ⟨stop-1,pat⟩ := by simp [rule,len,early,later]
        rw [image]
        simp only [Option.some.injEq,exists_eq_left']
        have fits : pat.length≤stop-1 := by omega
        simp only [fits_window,len,fits,true_and,longer,after i _ b pat w later,
          show stop-1-pat.length=stop-pat.length-1 by omega]
        exact and_congr_left fun _=>by omega
      · have cross := crossing i (stop-pat.length) b pat w hi (by omega) (by omega)
        let k := i-(stop-pat.length)
        change _ ↔ pat[k]?=some b ∧ Reads (stop-pat.length) (pat.eraseIdx k) w at cross
        have size : (pat.eraseIdx k).length=pat.length-1 := List.length_eraseIdx_of_lt (by dsimp [k]; omega)
        by_cases bit : pat[k]?=some b
        · have image : rule i b ⟨stop,pat⟩=some ⟨stop-1,pat.eraseIdx k⟩ := by
            simp [rule,k,len,early,later,show pat[i-(stop-pat.length)]?=some b from bit]
          rw [image]
          simp only [Option.some.injEq,exists_eq_left']
          have origin : stop-1-(pat.length-1)=stop-pat.length := by omega
          simp only [fits_window,len,longer,size,show pat.length-1≤stop-1 by omega,
            origin,cross,bit,true_and]
          exact and_congr_left fun _=>by omega
        · have image : rule i b ⟨stop,pat⟩=none := by
            simp [rule,len,early,later,show ¬pat[i-(stop-pat.length)]?=some b from bit]
          have miss : ¬Fits ⟨stop,pat⟩ (w.insertIdx i b) :=
            fun hit=>bit ((cross.mp ((fits_window ..).mp hit).2.2).1)
          simp [image,miss]
  · simp [rule,len,fits_window]

/-- Validity on an ordinary list agrees exactly with validity after inserting
the fixed bit. Both endpoints of a length-n word are permitted insertion sites. -/
theorem valid_list (i : ℕ) (b : Bool) (rs : List Ban) (w : List Bool) (hi : i≤w.length) :
    Valid (rules i b rs) w ↔ Valid rs (w.insertIdx i b) := by
  constructor
  · intro ok p hp hit
    obtain ⟨q,e,hq⟩ := (rule_fits i b p w hi).mp hit
    exact ok q (List.mem_filterMap.mpr ⟨p,hp,e⟩) hq
  · intro ok q hq hit
    obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp hq
    exact ok p hp ((rule_fits i b p w hi).mpr ⟨q,e,hit⟩)

/-- The list and tuple insertions use the same coordinate convention. -/
theorem insert_word (i : Fin (n+1)) (b : Bool) (a : Fin n→Bool) :
    (List.ofFn a).insertIdx i.val b = List.ofFn (i.insertNth (α:=fun _=>Bool) b a) := by
  have inside : i.val≤(List.ofFn a).length := by simpa using Nat.le_of_lt_succ i.isLt
  have size : ((List.ofFn a).insertIdx i.val b).length=n+1 := by
    rw [List.length_insertIdx_of_le_length inside,List.length_ofFn]
  have entry (j : Fin (n+1)) :
      ((List.ofFn a).insertIdx i.val b)[j.val]?=some (i.insertNth (α:=fun _=>Bool) b a j) := by
    refine i.succAboveCases ?_ (fun k=>?_) j
    · rw [List.getElem?_insertIdx_self,if_pos inside,Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      by_cases small : k.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt i k small,List.getElem?_insertIdx_of_lt small]
        simp [List.getElem?_ofFn]
      · rw [Fin.succAbove_of_le_castSucc i k (le_of_not_gt small)]
        have later : i.val<k.succ.val := by
          change ¬k.val < i.val at small
          change i.val<k.val+1
          omega
        rw [List.getElem?_insertIdx_of_gt later]
        simp [List.getElem?_ofFn]
  apply List.ext_getElem?
  intro j
  by_cases inside : j<n+1
  · rw [List.getElem?_ofFn,dif_pos inside]
    exact entry ⟨j,inside⟩
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

theorem valid (i : Fin (n+1)) (b : Bool) (rs : List Ban) (a : Fin n→Bool) :
    Valid (rules i.val b rs) (List.ofFn a) ↔ Valid rs (List.ofFn (i.insertNth (α:=fun _=>Bool) b a)) := by
  rw [← insert_word]
  exact valid_list i.val b rs _ (by simpa using Nat.le_of_lt_succ i.isLt)

/-- Slice any exact dictionary for a predicate, preserving a bound on its
number of rules and agreement on every remaining assignment. -/
theorem exact_section (i : Fin (n+1)) (b : Bool) (rs : List Ban)
    (P : (Fin (n+1)→Bool)→Prop) (exact_ : ∀x,Valid rs (List.ofFn x) ↔ P x) :
    (rules i.val b rs).length≤rs.length ∧ ∀a : Fin n→Bool,
      Valid (rules i.val b rs) (List.ofFn a) ↔ P (i.insertNth (α:=fun _=>Bool) b a) :=
  ⟨length_le ..,fun a=>(valid i b rs a).trans (exact_ _)⟩

/-- Delete a distinguished site from any public ordering while preserving
the order of all remaining sites. -/
def order (o : Fin (n+1) ≃ V) (v : V) : Fin n ≃ {z : V // z≠v} :=
  (finSuccAboveEquiv (o.symm v)).trans (o.subtypeEquiv (fun _=>o.eq_symm_apply.not))

@[simp] theorem order_apply (o : Fin (n+1) ≃ V) (v : V) (j : Fin n) :
    ((order o v) j).val=o ((o.symm v).succAbove j) := rfl

/-- The compiled dictionary evaluates the restriction of the same named
assignment to the induced order. -/
theorem ordered (o : Fin (n+1) ≃ V) (v : V) (rs : List Ban) (a : V→Bool) :
    Valid (rules (o.symm v).val (a v) rs) (List.ofFn (fun j=>a ((order o v) j).val)) ↔
      Valid rs (List.ofFn (a ∘ o)) := by
  rw [valid]
  have history : (o.symm v).insertNth (α:=fun _=>Bool) (a v) (fun j=>a ((order o v) j).val) = a ∘ o := by
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp,rfl⟩
  rw [history]

end PhysicalPnp.AnchoredWord.Section
