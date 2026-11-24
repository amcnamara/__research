import PhysicalPnp.ClauseSyndromeFallback
import PhysicalPnp.ClauseSyndromeCycle

/-! Count the extractions made by the complete reader on singleton blocks
in any order. A proper, unreachable suffix really exhausts every ternary
setting. For the target supported on every remaining coordinate, each off
branch fails before the next left choice succeeds. -/
namespace PhysicalPnp.ClauseSyndrome.Fallback

open scoped symmDiff
open Cycle (cell)
open private output_weight from PhysicalPnp.ClauseSyndromeCycle

def singles (is : List (Fin (n+1))) := is.map fun i=>[cell i]

@[simp] theorem singles_cons (a : Fin (n+1)) (is : List (Fin (n+1))) :
    singles (a::is)=[cell a]::singles is := rfl

@[simp] theorem flatten_singles (is : List (Fin (n+1))) : (singles is).flatten=is.map cell := by
  induction is with | nil=>rfl | cons a is ih=>simp [ih]

theorem proper_slow (is : List (Fin (n+1))) (unique : is.Nodup) (nonempty : is≠[])
    (proper : is.length<n+1) : (compile (singles is)).saturated=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have full:=certified_span (singles is) (((metadata _).2.trans (build_data _).2) ▸ yes)
  rw [flatten_singles] at full
  have nonempty' : is.toFinset.Nonempty := by
    obtain ⟨a,ha⟩:=List.exists_mem_of_ne_nil is nonempty
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  have short : is.toFinset≠Finset.univ := by
    intro eq
    have h:=congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup unique,Finset.card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨feasible,absent⟩ := Cycle.missed_in_order is unique nonempty' short
  exact absent (full ▸ feasible)

private theorem terminal_miss (c : Cell r) (t : Signal r) (outside : t∉outputs [c]) :
    ((compile [[c]]).run t).calls=3 := by
  have miss : (inspect [] t (menu [c])).value=none := by
    cases res : (inspect [] t (menu [c])).value with
    | none=>rfl
    | some p=>
      have yes : lookup [] (menu [c]) t=some p := (inspect_spec ..).1 ▸ res
      obtain ⟨read,z⟩:=lookup_sound _ _ _ _ yes
      have eq : p.1=t := by simpa [span,Finset.symmDiff_eq_empty] using z
      exact False.elim (outside (eq ▸ (reachable ..).mpr ⟨p.2,read⟩))
  have calls:=inspect_miss [] t (menu [c]) miss
  simp only [compile,if_true,miss]
  simpa using calls

private theorem search_miss (c : Cell r) (gs : List (List (Cell r))) (t : Signal r) (m : ℕ)
    (slow : (compile gs).saturated=false) (fail : ∀p∈menu [c],
      ((compile gs).run (p.1 ∆ t)).value=none ∧ ((compile gs).run (p.1 ∆ t)).calls=m) :
    ((compile ([c]::gs)).run t).calls=3*m := by
  let f := extend (compile gs).run t
  have all_ := all_failed f (menu [c]) (fun p hp=>by simp [f,extend,(fail p hp).1])
  have cm : ((menu [c]).map (fun p=>(f p).calls)) = List.replicate (menu [c]).length m := by
    rw [←List.map_const']
    exact List.map_congr_left fun p hp=>(fail p hp).2
  simp only [compile,slow,Bool.false_eq_true,if_false]
  rw [all_,cm,menu_length,List.length_singleton,pow_one,List.sum_replicate,smul_eq_mul]

/-- Applies to every unreachable target, not just a single hard request. -/
theorem exhaustive (is : List (Fin (n+1))) (unique : is.Nodup) (nonempty : is≠[])
    (proper : is.length<n+1) (t : Signal (n+1)) (outside : t∉outputs (is.map cell)) :
    ((compile (singles is)).run t).value=none ∧ ((compile (singles is)).run t).calls=3^is.length := by
  refine ⟨(run_none ..).mpr (by simpa using outside),?_⟩
  induction is generalizing t with
  | nil=>contradiction
  | cons a is ih=>
    obtain ⟨_,nd⟩:=List.nodup_cons.mp unique
    by_cases last : is=[]
    · subst is; exact terminal_miss (cell a) t outside
    · have small : is.length<n+1 := by simp only [List.length_cons] at proper; omega
      rw [singles_cons,List.length_cons,pow_succ,Nat.mul_comm]
      apply search_miss (cell a) (singles is) t (3^is.length) (proper_slow is nd last small)
      intro p hp
      have region : p.1∈outputs [cell a] := (reachable ..).mpr ⟨p.2,(menu_iff ..).mp hp⟩
      have avoid : p.1 ∆ t ∉ outputs (is.map cell) := fun inside=>
        outside ((outputs_split [cell a] (is.map cell) t).mpr ⟨p.1,region,inside⟩)
      exact ⟨(run_none ..).mpr (by simpa using avoid),ih nd last small _ avoid⟩

private theorem terminal_yes (i : Fin (n+1)) :
    ((compile [[cell i]]).run {i}).value=some [.left] ∧ ((compile [[cell i]]).run {i}).calls=2 := by
  simp [compile,inspect,singleton_menu,extend,gauss,cell]

private theorem second (c : Cell r) (gs : List (List (Cell r))) (t : Signal r) (xs : List Choice)
    (slow : (compile gs).saturated=false) (off : ((compile gs).run t).value=none)
    (yes : ((compile gs).run (c.left ∆ t)).value=some xs) :
    ((compile ([c]::gs)).run t).value=some (.left::xs) ∧
    ((compile ([c]::gs)).run t).calls=((compile gs).run t).calls+((compile gs).run (c.left ∆ t)).calls := by
  simp only [compile,slow,Bool.false_eq_true,if_false,singleton_menu,first,extend,empty_add,
    off,yes,Option.map_none,Option.isSome_none,Option.map_some,Option.isSome_some,if_true,
    List.singleton_append,true_and]
  exact ⟨rfl,rfl⟩

/-- Exact number of public `gauss` evaluations during target extraction.
Any order of the surviving distinct cell names gives the same count. -/
theorem exact_calls (is : List (Fin (n+1))) (unique : is.Nodup) (nonempty : is≠[]) :
    ((compile (singles is)).run is.toFinset).value=some (is.map fun _=>Choice.left) ∧
    2*((compile (singles is)).run is.toFinset).calls=3^is.length+1 := by
  induction is with
  | nil=>contradiction
  | cons a is ih=>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp unique
    by_cases last : is=[]
    · subst is
      obtain ⟨v,c⟩:=terminal_yes a
      simpa only [singles_cons,singles,List.map_nil,List.map_cons,List.toFinset_cons,List.toFinset_nil,
        List.length_cons,List.length_nil,pow_one] using And.intro v (show 2*((compile [[cell a]]).run {a}).calls=4 by omega)
    · have nt : (a::is).length≤n+1 := by
        have := Finset.card_le_univ (a::is).toFinset
        simpa only [List.toFinset_card_of_nodup unique,Fintype.card_fin] using this
      have small : is.length<n+1 := by simp only [List.length_cons] at nt; omega
      let t := (a::is).toFinset
      have miss : t∉outputs (is.map cell) := by
        intro m
        have s := output_weight is t m
        rw [show t=(a::is).toFinset from rfl,List.toFinset_card_of_nodup unique,List.length_cons] at s
        omega
      have remove : (cell a).left ∆ t=is.toFinset := by
        ext j
        by_cases h : j=a <;> simp_all [t,cell,Finset.mem_symmDiff]
      obtain ⟨ov,oc⟩:=exhaustive is nd last small t miss
      obtain ⟨lv,lc⟩:=ih nd last
      have good : ((compile (singles is)).run ((cell a).left ∆ t)).value=some (is.map fun _=>Choice.left) := by rwa [remove]
      obtain ⟨v,c⟩:=second (cell a) (singles is) t _ (proper_slow is nd last small) ov good
      rw [remove,oc] at c
      refine ⟨v,?_⟩
      change 2*((compile ([cell a]::singles is)).run t).calls=3^(is.length+1)+1
      rw [c,pow_succ]
      omega

end PhysicalPnp.ClauseSyndrome.Fallback
