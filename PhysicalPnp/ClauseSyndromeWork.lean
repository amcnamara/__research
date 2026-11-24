import PhysicalPnp.ClauseSyndromeReader

/-! Count actual Gaussian membership calls in certification and in the fast
witness path. Scope sizes are explicit. These ledgers charge a column
elimination separately from enumerating legal settings inside one block. -/
namespace PhysicalPnp.ClauseSyndrome

open scoped symmDiff
open private extendRow from PhysicalPnp.ClauseSyndromeReader

structure Counted (α : Type*) where
  value : α
  calls : ℕ

def inspect (prev : List (Signal r)) (t : Signal r) : List (Signal r × List Choice) →
    Counted (Option (Signal r × List Choice))
  | []=>⟨none,0⟩
  | p::rows=>if gauss prev (p.1 ∆ t) then ⟨some p,1⟩ else
      let next:=inspect prev t rows
      ⟨next.value,next.calls+1⟩

theorem inspect_spec (prev : List (Signal r)) (t : Signal r) (rows : List (Signal r × List Choice)) :
    (inspect prev t rows).value=lookup prev rows t ∧ (inspect prev t rows).calls≤rows.length := by
  induction rows with
  | nil=>simp [inspect,lookup]
  | cons p rows ih=>
    by_cases yes : gauss prev (p.1 ∆ t)=true
    · simp [inspect,lookup,yes]
    · simp [inspect,lookup,yes,lookup] at ih ⊢
      exact ih

def screen (prev : List (Signal r)) (rows : List (Signal r × List Choice)) :
    List (Signal r) → Counted Bool
  | []=>⟨true,0⟩
  | t::ts=>
    let entry := inspect prev t rows
    if entry.value.isSome then
      let tail := screen prev rows ts
      ⟨tail.value,entry.calls+tail.calls⟩
    else ⟨false,entry.calls⟩

theorem screen_spec (prev : List (Signal r)) (rows : List (Signal r × List Choice)) (ts : List (Signal r)) :
    (screen prev rows ts).value=ts.all (fun t=>(lookup prev rows t).isSome) ∧
    (screen prev rows ts).calls≤ts.length*rows.length := by
  induction ts with
  | nil=>simp [screen]
  | cons t ts ih=>
    have h := inspect_spec prev t rows
    by_cases ok : (inspect prev t rows).value.isSome=true
    · rw [screen,if_pos ok]
      simp only [List.all_cons,←h.1,ok,Bool.true_and,List.length_cons,Nat.succ_mul]
      exact ⟨ih.1,by have := ih.2; omega⟩
    · rw [screen,if_neg ok]
      simp only [List.all_cons,←h.1,Bool.eq_false_iff.mpr ok,Bool.false_and,List.length_cons,Nat.succ_mul]
      exact ⟨True.intro,by omega⟩

@[simp] theorem columns_length (cs : List (Cell r)) : (columns cs).length=2*cs.length := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp only [columns,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at ih ⊢; omega

def prepareWork : List (List (Cell r)) → Counted Bool
  | []=>⟨true,0⟩
  | g::gs=>
    let tail:=prepareWork gs
    if tail.value then
      let block:=screen (columns gs.flatten) (menu g) (relaxed (columns g))
      ⟨block.value,tail.calls+block.calls⟩
    else ⟨false,tail.calls⟩

theorem prepare_bounds (gs : List (List (Cell r))) :
    (prepareWork gs).value=certified gs ∧
    (prepareWork gs).calls≤(gs.map (fun g=>12^g.length)).sum := by
  induction gs with
  | nil=>simp [prepareWork,certified]
  | cons g gs ih=>
    have block:=screen_spec (columns gs.flatten) (menu g) (relaxed (columns g))
    have count : (relaxed (columns g)).length*(menu g).length=12^g.length := by
      rw [relaxed_length,columns_length,menu_length,pow_mul,←mul_pow]; rfl
    rw [count] at block
    by_cases ok : (prepareWork gs).value=true
    · simp only [prepareWork,ok,if_true,certified,←ih.1,Bool.true_and,List.map_cons,List.sum_cons,promotes]
      exact ⟨block.1,by have := ih.2; omega⟩
    · simp only [prepareWork,Bool.eq_false_iff.mpr ok,Bool.false_eq_true,if_false,certified,←ih.1,Bool.false_and,List.map_cons,List.sum_cons]
      exact ⟨True.intro,by have := ih.2; omega⟩

/-- Extraction after certification. Each inspected row pays one Gaussian
membership test and a successful row fixes the settings of its whole block. -/
def fast : List (List (Cell r)) → Signal r → Counted (Option (List Choice))
  | [],t=>⟨if t=∅ then some [] else none,0⟩
  | g::gs,t=>
    let scan := inspect (columns gs.flatten) t (menu g)
    match scan.value with
    | none=>⟨none,scan.calls⟩
    | some (u,front)=>
      let tail:=fast gs (u ∆ t)
      ⟨tail.value.map (front++·),scan.calls+tail.calls⟩

theorem fast_bounds (gs : List (List (Cell r))) (t : Signal r) (sat : certified gs=true) :
    (fast gs t).value=(build gs).run t ∧ (fast gs t).calls≤(gs.map (fun g=>3^g.length)).sum := by
  induction gs generalizing t with
  | nil=>simp [fast,build]
  | cons g gs ih=>
    have free := (Bool.and_eq_true_iff.mp sat).1
    have h := inspect_spec (columns gs.flatten) t (menu g)
    rw [menu_length] at h
    have data := build_data gs
    cases hit : (inspect (columns gs.flatten) t (menu g)).value with
    | none=>
      simp [fast,build,hit,data.1,data.2,free,←h.1]
      omega
    | some p=>
      obtain ⟨u,front⟩:=p
      have tail := ih (u ∆ t) free
      simp only [fast,build,hit,data.1,data.2,free,if_true,←h.1,Option.bind_some,extendRow,List.map_cons,List.sum_cons]
      exact ⟨by rw [tail.1]; rfl,by have := tail.2; omega⟩

/-- Maximum number of target/column reductions in one membership test. -/
def reductions : (xs : List (Signal r)) → Signal r → ℕ
  | [],_=>0
  | a::xs,t=>
    if h : a.Nonempty then
      let f:=reduceAt a (a.min' h)
      xs.length+1+reductions (xs.map f) (f t)
    else reductions xs t
termination_by xs _=>xs.length

theorem reduction_bound (xs : List (Signal r)) (t : Signal r) :
    reductions xs t≤xs.length^2 := by
  fun_induction reductions xs t with
  | case1=>simp [reductions]
  | case2 a xs t h f ih=>
    simp only [reductions,dif_pos h,List.length_cons]
    have tail : reductions (xs.map f) (f t)≤xs.length^2 := by simpa using ih
    change xs.length+1+reductions (xs.map f) (f t)≤_
    simp only [pow_two,Nat.add_mul,Nat.mul_add,one_mul,mul_one] at tail ⊢; omega
  | case3 a xs t h ih=>simp only [reductions,dif_neg h,List.length_cons,pow_two,Nat.add_mul,Nat.mul_add,one_mul,mul_one] at ih ⊢; omega

end PhysicalPnp.ClauseSyndrome
