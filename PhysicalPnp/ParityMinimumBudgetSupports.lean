import PhysicalPnp.ParityMinimum
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Bounds

/-! Enumerate only supports of cardinality at most B. Mathlib's sublistsLen
branches on the desired length and uses a continuation to emit each sublist.
Input order is preserved, including when different items carry equal columns. -/
namespace PhysicalPnp.ParityMinimumBudget

open ParityMinimum (Bits zero add syndrome cost)

def candidates (t B : ℕ) : List (List (Fin t)) :=
  (List.ofFn (fun j : Fin (min t B+1)=>(List.finRange t).sublistsLen j.val)).flatten

theorem mem_candidates (s : List (Fin t)) :
    s∈candidates t B ↔ s.Sublist (List.finRange t) ∧ s.length≤B := by
  simp only [candidates,List.mem_flatten,List.mem_ofFn,exists_exists_eq_and,List.mem_sublistsLen]
  constructor
  · rintro ⟨j,sub,e⟩
    exact ⟨sub,by have := j.isLt; omega⟩
  · rintro ⟨sub,len⟩
    have max : s.length≤t := by simpa using sub.length_le
    exact ⟨⟨s.length,by omega⟩,sub,rfl⟩

theorem candidate_count (t B : ℕ) :
    (candidates t B).length=∑ j : Fin (min t B+1),t.choose j.val := by
  rw [candidates,List.length_flatten,List.map_ofFn]
  simp only [List.length_sublistsLen,List.length_finRange,List.sum_ofFn,Function.comp_apply]

theorem polynomial_bound (t B : ℕ) : (candidates t B).length≤(B+1)*(t+1)^B := by
  rw [candidate_count]
  calc
    _ ≤ ∑ _ : Fin (min t B+1),(t+1)^B := by
      apply Finset.sum_le_sum
      intro j _
      exact (Nat.choose_le_pow t j.val).trans <| (Nat.pow_le_pow_left (by omega : t≤t+1) j.val).trans
        (Nat.pow_le_pow_right (by omega : 0<t+1) (by have := j.isLt; omega))
    _ = (min t B+1)*(t+1)^B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem zero_candidates (t : ℕ) : candidates t 0=[[]] := by simp [candidates]
theorem one_count (t : ℕ) : (candidates t 1).length=t+1 := by
  rw [candidate_count]
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.min_eq_right (by omega : 1≤t+1)]
    rw [Fin.sum_univ_two]
    simp [add_comm]

def mask (s : List (Fin t)) : Bits t := fun i=>decide (i∈s)
def active (e : Bits t) := (List.finRange t).filter e

@[simp] theorem mask_active (e : Bits t) : mask (active e)=e := by funext i; simp [mask,active]

theorem active_mask (s : List (Fin t)) (sub : s.Sublist (List.finRange t)) : active (mask s)=s := by
  have rel : s.Sublist (active (mask s)) := List.sublist_filter_iff.mpr
    ⟨s,sub,(List.filter_eq_self.mpr (fun i hi=>by simp [mask,hi])).symm⟩
  have setEq : (active (mask s)).toFinset=s.toFinset := by ext i; simp [active,mask]
  have len := congrArg Finset.card setEq
  have nd : (active (mask s)).Nodup := (List.nodup_finRange t).filter (mask s)
  rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (sub.nodup (List.nodup_finRange t))] at len
  exact (rel.eq_of_length len.symm).symm

private theorem active_succ (e : Bits (t+1)) :
    active e=(if e 0 then [0] else [])++(active (Fin.tail e)).map Fin.succ := by
  unfold active
  rw [List.finRange_succ,List.filter_cons,List.filter_map]
  cases h : e 0 <;> simp [h,Fin.tail,Function.comp_def] <;> rfl

def sumColumns (c : α→Bits k) : List α→Bits k
  | [] => zero k
  | i::s => add (c i) (sumColumns c s)

private theorem sumColumns_map (c : β→Bits k) (f : α→β) (s : List α) :
    sumColumns c (s.map f)=sumColumns (fun i=>c (f i)) s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [sumColumns,ih]

theorem columns_active (column : Fin t→Bits k) (e : Bits t) :
    sumColumns column (active e)=syndrome column e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [active_succ,syndrome]
    cases v : e 0 <;> simp only [v,Bool.false_eq_true,if_false,if_true,List.nil_append,
      List.cons_append,sumColumns,sumColumns_map]
    · exact ih (Fin.tail column) (Fin.tail e)
    · exact congrArg (add (column 0)) (ih (Fin.tail column) (Fin.tail e))

def sumWeight (w : α→ℕ) (s : List α) := (s.map w).sum

theorem weight_active (weight : Fin t→ℕ) (e : Bits t) : sumWeight weight (active e)=cost weight e := by
  induction t with
  | zero => simp [active,cost,sumWeight]
  | succ t ih =>
    rw [active_succ,cost,Fin.sum_univ_succ]
    cases v : e 0 <;> simpa [v,sumWeight,List.map_map,Function.comp_def,Fin.tail,cost] using
      (show (if e 0 then weight 0 else 0)+sumWeight (Fin.tail weight) (active (Fin.tail e))=
        (if e 0 then weight 0 else 0)+cost (Fin.tail weight) (Fin.tail e) from
        congrArg ((if e 0 then weight 0 else 0)+·) (ih (Fin.tail weight) (Fin.tail e)))

theorem active_length (weight : Fin t→ℕ) (positive : ∀i,0<weight i) (e : Bits t) :
    (active e).length≤cost weight e := by
  rw [←weight_active]
  have h (s : List (Fin t)) : s.length≤sumWeight weight s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      change s.length+1≤weight i+sumWeight weight s
      have := positive i
      omega
  exact h _

end PhysicalPnp.ParityMinimumBudget
