import PhysicalPnp.ClauseSyndromeWork

/-! Instrument the complete syndrome reader at its actual short-circuit
operations. Each unit counted in `run` is one call to Gaussian membership
in a lookup after preparation. Unsuccessful trials and successful early
returns use exactly the order and the predicate of the public reader. -/
namespace PhysicalPnp.ClauseSyndrome.Fallback

open scoped symmDiff
open private extendRow from PhysicalPnp.ClauseSyndromeReader

abbrev Report (α : Type*) := Counted (Option α)

def first (f : α→Report β) : List α→Report β
  | []=>⟨none,0⟩
  | a::as=>
    let one:=f a
    if one.value.isSome then one else
      let later:=first f as
      ⟨later.value,one.calls+later.calls⟩

theorem first_value (f : α→Report β) (xs : List α) :
    (first f xs).value=xs.findSome? (fun a=>(f a).value) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases e:(f x).value <;> simp [first,List.findSome?,e,ih]

/-- The continuation appends the front settings once its tail succeeds. -/
def extend (run : Signal r→Report (List Choice)) (t : Signal r) (p : Signal r × List Choice) : Report (List Choice) :=
  let child:=run (p.1 ∆ t)
  ⟨child.value.map (p.2++·),child.calls⟩

structure Meter (r : ℕ) where
  cols : List (Signal r)
  saturated : Bool
  run : Signal r→Report (List Choice)

def compile : List (List (Cell r))→Meter r
  | []=>⟨[],true,fun t=>⟨if t=∅ then some [] else none,0⟩⟩
  | g::gs=>
    let tail:=compile gs
    let rows:=menu g
    ⟨columns g++tail.cols,tail.saturated && (relaxed (columns g)).all (fun t=>(lookup tail.cols rows t).isSome),
      fun t=>if tail.saturated then
        let scan:=inspect tail.cols t rows
        match scan.value with
        | none=>⟨none,scan.calls⟩
        | some p=>
          let child:=extend tail.run t p
          ⟨child.value,scan.calls+child.calls⟩
      else first (extend tail.run t) rows⟩

theorem metadata (gs : List (List (Cell r))) :
    (compile gs).cols=(build gs).cols ∧ (compile gs).saturated=(build gs).saturated := by
  induction gs with | nil=>exact ⟨rfl,rfl⟩ | cons g gs ih=>simp only [compile,build,ih.1,ih.2,true_and]

theorem faithful (gs : List (List (Cell r))) (t : Signal r) :
    ((compile gs).run t).value=(build gs).run t := by
  induction gs generalizing t with
  | nil=>rfl
  | cons g gs ih=>
    have data:=metadata gs
    by_cases free : (compile gs).saturated=true
    · have sat : (build gs).saturated=true := data.2 ▸ free
      simp only [compile,build,free,sat,if_true,data.1]
      cases h : (inspect (build gs).cols t (menu g)).value with
      | none=>rw [←(inspect_spec ..).1,h]; rfl
      | some p=>rw [←(inspect_spec ..).1,h]; simp only [Option.bind_some,extend,extendRow,ih]; rfl
    · have f : (compile gs).saturated=false := Bool.eq_false_iff.mpr free
      have s : (build gs).saturated=false := data.2 ▸ f
      simp only [compile,build,f,s,Bool.false_eq_true,if_false,first_value,extend,extendRow,ih]
      rfl

theorem run_none (gs : List (List (Cell r))) (t : Signal r) :
    ((compile gs).run t).value=none ↔ t∉outputs gs.flatten := by
  rw [faithful,←complete]
  cases (build gs).run t <;> simp

theorem singleton_menu (c : Cell r) : menu [c]=[
    (∅,[Choice.off]),(c.left,[Choice.left]),(c.right,[Choice.right])] := by
  simp [menu,options,Cell.read]

theorem inspect_miss (prev : List (Signal r)) (t : Signal r) (rows : List (Signal r×List Choice))
    (h : (inspect prev t rows).value=none) : (inspect prev t rows).calls=rows.length := by
  induction rows with
  | nil=>rfl
  | cons p ps ih=>
    by_cases found : gauss prev (p.1 ∆ t)=true
    · simp [inspect,found] at h
    · simp only [inspect,if_neg found] at h ⊢
      simp [ih h]

/-- Every failed row in a complete unsuccessful fallback is actually
visited. The total is the sum of the costs of all its continuations. -/
theorem all_failed (f : α→Report β) (xs : List α) (none_ : ∀a∈xs,(f a).value=none) :
    (first f xs).calls=(xs.map (fun a=>(f a).calls)).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have off:=none_ a List.mem_cons_self
    simp [first,off,ih (fun b hb=>none_ b (List.mem_cons_of_mem a hb))]

end PhysicalPnp.ClauseSyndrome.Fallback
