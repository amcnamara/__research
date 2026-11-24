import PhysicalPnp.ClauseFrontierForestControl
import PhysicalPnp.ClauseFrontierForestCounts

/-! The CNF's original public row order is a certified removal order for
every supplied affine ambient space. After a pin the same selected parents
give the exact number of surviving assignments. -/
namespace PhysicalPnp.ClauseFrontierForestControl
open Std.Sat
open ClauseFrontierForest
open ClauseFrontierFlatCount (space failureCount)
open ClauseLocalAffine (Equation)

theorem banks_nodup : (Transmission.assignments 3).Nodup :=
  (List.nodup_finRange _).map (Transmission.wordIndex 3).symm.injective

theorem codes_nodup (n : ℕ) : (codes n).Nodup := by
  rw [codes,List.nodup_append]
  exact ⟨(List.nodup_finRange _).map (Option.some_injective _),by simp,by simp⟩

theorem leaves_nodup (n : ℕ) (yes : Bool) : (leaves n yes).Nodup :=
  (banks_nodup.product (codes_nodup n)).filter _

/-- Any nonempty overlap with a different row lies in the child's hub. -/
theorem overlap (n : ℕ) (l : Leaf n) (j : Label n) (different : j≠.inl l)
    (x : Bits n) (child : (row n (.inl l)).eval x=false)
    (other : (row n j).eval x=false) : (row n (.inr l.1)).eval x=false := by
  obtain ⟨bank_,i⟩:=l
  obtain ⟨address,value⟩:=(leaf_false ..).mp child
  cases j with
  | inl m=>
    obtain ⟨w,k⟩:=m
    obtain ⟨aw,ak⟩:=(leaf_false ..).mp other
    exact (different (by rw [←aw,←ak,address,value])).elim
  | inr w=>
    obtain ⟨_,guard⟩:=(hub_false ..).mp other
    exact (hub_false ..).mpr ⟨address,guard⟩

theorem hubs_disjoint (n : ℕ) (u w : Bank) (different : u≠w) (x : Bits n)
    (one : (row n (.inr u)).eval x=false) (two : (row n (.inr w)).eval x=false) : False :=
  different (((hub_false ..).mp one).1.symm.trans ((hub_false ..).mp two).1)

private def leafRow (n : ℕ) (l : Leaf n) := row n (.inl l)
private def hubRow (n : ℕ) (w : Bank) := row n (.inr w)

private theorem hubs_valid (n : ℕ) (es : List (Equation (width n))) (ws : List Bank)
    (nd : ws.Nodup) : ValidOrder (failureCount es) (ws.map (hubRow n)) := by
  induction ws with
  | nil=>trivial
  | cons w ws ih=>
    obtain ⟨absent,clean⟩:=List.nodup_cons.mp nd
    constructor
    · cases ws with
      | nil=>exact Or.inl rfl
      | cons v vs=>
        refine Or.inr ⟨hubRow n v,List.mem_cons_self,?_⟩
        apply (ear_contains _ fails _ (query_exact es) _ _ _).mpr
        intro j hj x _ h1 h2
        obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hj
        exact (hubs_disjoint n w k (fun eq=>absent (eq ▸ hk)) x
          ((mem_fails ..).mp h1) ((mem_fails ..).mp h2)).elim
    · exact ih clean

private theorem list_valid (n : ℕ) (es : List (Equation (width n))) (ls : List (Leaf n))
    (nd : ls.Nodup) : ValidOrder (failureCount es)
      (ls.map (leafRow n)++(Transmission.assignments 3).map (hubRow n)) := by
  induction ls with
  | nil=>exact hubs_valid n es (Transmission.assignments 3) banks_nodup
  | cons l ls ih=>
    obtain ⟨absent,clean⟩:=List.nodup_cons.mp nd
    constructor
    · refine Or.inr ⟨hubRow n l.1,List.mem_append_right _ (List.mem_map.mpr
        ⟨l.1,Transmission.mem_assignments _,rfl⟩),?_⟩
      apply (ear_contains _ fails _ (query_exact es) _ _ _).mpr
      intro j hj x _ h1 h2
      apply (mem_fails ..).mpr
      obtain hit|hit:=List.mem_append.mp hj
      · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hit
        exact overlap n l (.inl k) (fun eq=>absent (Sum.inl.inj eq ▸ hk)) x
          ((mem_fails ..).mp h1) ((mem_fails ..).mp h2)
      · obtain ⟨w,_,rfl⟩:=List.mem_map.mp hit
        exact overlap n l (.inr w) (by simp) x ((mem_fails ..).mp h1) ((mem_fails ..).mp h2)
    · exact ih clean

theorem order_valid (n : ℕ) (yes : Bool) (es : List (Equation (width n))) :
    ValidOrder (failureCount es) (formula n yes) := by
  simpa only [formula,ids,List.map_append,List.map_map,Function.comp_def,leafRow,hubRow] using
    list_valid n es (leaves n yes) (leaves_nodup n yes)

/-- The actual count-based parent search succeeds without a supplied parent
hint for either input, and for any starting affine equations. -/
theorem certified (n : ℕ) (yes : Bool) (es : List (Equation (width n))) :
    (prepare (failureCount es) (formula n yes)).certified=true :=
  (prepare_certified ..).mpr (order_valid n yes es)

/-- Every affine pinning below the compilation space is counted exactly. -/
theorem exact_pins (n : ℕ) (yes : Bool) (es cur : List (Equation (width n)))
    (sub : space cur ⊆ space es) :
    lower (prepare (failureCount es) (formula n yes)) cur =
      if yes && decide (allOn n∈space cur) then 1 else 0 := by
  rw [(lower_spec es cur sub (formula n yes)).2 (certified n yes es)]
  by_cases h : yes=true ∧ allOn n∈space cur
  · obtain ⟨rfl,hit⟩:=h
    have single : solutions cur (formula n true)={allOn n} := by
      ext x
      simp only [solutions,Finset.mem_filter,model,true_and,Finset.mem_singleton]
      exact ⟨And.right,fun eq=>⟨eq ▸ hit,eq⟩⟩
    simp [single,hit]
  · have empty : solutions cur (formula n yes)=∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro x hx
      obtain ⟨mem,ok⟩:=Finset.mem_filter.mp hx
      obtain ⟨good,rfl⟩:=(model ..).mp ok
      exact h ⟨good,mem⟩
    have no : ¬(yes && decide (allOn n∈space cur))=true := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
    simp only [empty,Finset.card_empty,if_neg no]

end PhysicalPnp.ClauseFrontierForestControl
