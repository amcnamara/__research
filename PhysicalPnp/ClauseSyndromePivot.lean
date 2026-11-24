import PhysicalPnp.ClauseSyndrome

/-! Column elimination for a proposed parity signal. Choosing a pivot coordinate
replaces each remaining column and the target by a representative modulo the
pivot column. The executable test never constructs a large span. -/
namespace PhysicalPnp.ClauseSyndrome

open scoped symmDiff

def reduceAt (a : Signal r) (p : Fin r) (s : Signal r) := if p∈s then a ∆ s else s

theorem reduce_zero (a : Signal r) (p : Fin r) : reduceAt a p ∅=∅ := by simp [reduceAt]

theorem reduce_add (a : Signal r) (p : Fin r) (s t : Signal r) :
    reduceAt a p (s ∆ t)=reduceAt a p s ∆ reduceAt a p t := by
  by_cases hs : p∈s <;> by_cases ht : p∈t <;>
    simp only [reduceAt,Finset.mem_symmDiff,hs,ht,not_true_eq_false,not_false_eq_true,
      and_false,and_true,true_and,false_and,or_self,or_true,or_false,if_true,if_false]
  all_goals simp only [symmDiff_assoc,symmDiff_left_comm s a,symmDiff_symmDiff_cancel_left]

theorem fiber (a : Signal r) (p : Fin r) (pivot : p∈a) (s t : Signal r) :
    reduceAt a p s=reduceAt a p t ↔ s=t ∨ s=a ∆ t := by
  constructor
  · intro eq
    by_cases hs : p∈s <;> by_cases ht : p∈t <;> simp [reduceAt,hs,ht] at eq
    · exact Or.inl eq
    · exact Or.inr (by simp [←eq])
    · exact Or.inr eq
    · exact Or.inl eq
  · rintro (rfl|rfl)
    · rfl
    · by_cases ht : p∈t <;> simp [reduceAt,Finset.mem_symmDiff,pivot,ht]

theorem map_span {r d : ℕ} (f : Signal r → Signal d) (zero : f ∅=∅) (add : ∀ a b,f (a ∆ b)=f a ∆ f b)
    (xs : List (Signal r)) : span (xs.map f)=(span xs).image f := by
  induction xs with
  | nil=>simp [span,zero]
  | cons a xs ih=>
    simp [span,ih,Finset.image_union,Finset.image_image,Function.comp_def,add]

theorem pivot_step (a : Signal r) (p : Fin r) (pivot : p∈a) (xs : List (Signal r)) (s : Signal r) :
    reduceAt a p s∈span (xs.map (reduceAt a p)) ↔ s∈span (a::xs) := by
  rw [map_span _ (reduce_zero ..) (reduce_add a p),Finset.mem_image,mem_span_cons]
  constructor
  · rintro ⟨t,ok,eq⟩
    rcases (fiber a p pivot t s).mp eq with rfl|rfl
    · exact Or.inl ok
    · exact Or.inr ok
  · rintro (ok|ok)
    · exact ⟨s,ok,rfl⟩
    · exact ⟨a ∆ s,ok,(fiber a p pivot _ s).mpr (Or.inr rfl)⟩

def gauss : (xs : List (Signal r)) → Signal r → Bool
  | [],s=>decide (s=∅)
  | a::xs,s=>
    if h : a.Nonempty then
      let pivot := reduceAt a (a.min' h)
      gauss (xs.map pivot) (pivot s)
    else gauss xs s
termination_by xs _=>xs.length

theorem gauss_iff (xs : List (Signal r)) (s : Signal r) : gauss xs s=true ↔ s∈span xs := by
  fun_induction gauss xs s with
  | case1 => simp [gauss,span]
  | case2 a xs s h f ih =>
    rw [gauss,dif_pos h]
    change gauss (xs.map f) (f s)=true ↔ _
    have step : gauss (xs.map f) (f s)=true ↔ f s∈span (xs.map f) := by simpa using ih
    exact step.trans (pivot_step a _ (a.min'_mem h) xs s)
  | case3 a xs s h ih =>
    have empty : a=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [gauss,dif_neg h,ih,mem_span_cons,empty,empty_add,or_self]

end PhysicalPnp.ClauseSyndrome
