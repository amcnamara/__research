import PhysicalPnp.WiringPrivatePairRead

/-! Every retained name has exactly three port occurrences, counted as
physical places even if two places in one junction carry the same name. -/
namespace PhysicalPnp.WiringPrivatePair

open SharingCircle (Order)
open WiringResidue (Wiring hits)

theorem core_hits (e σ : Order n) (k : Fin n) : hits (Circle.core e σ) k=3 := by
  let one (i : Fin n) : Wiring (Fin n) := [⟨i,e i,σ i⟩]
  have flattened : (List.finRange n).flatMap one=Circle.core e σ := List.flatMap_pure_eq_map _ _
  let flag (i : Fin n) := if i=k then 1 else 0
  have each (i : Fin n) : hits (one i) k=flag i+flag (e i)+flag (σ i) := by
    simp only [one,hits,List.flatMap_cons,SharingCircle.Triple.sites,List.flatMap_nil,List.append_nil,
      List.count_cons,List.count_nil,beq_iff_eq,zero_add,flag]
    omega
  have total : ∑i,flag i=1 := by simp [flag]
  rw [←flattened,WiringResidue.all_hits]
  simp only [each,Finset.sum_add_distrib,Equiv.sum_comp e flag,Equiv.sum_comp σ flag,total]

theorem saturated [DecidableEq V] (e σ : Order n) (f : Fin n→V) (inj : Function.Injective f) :
    find (rename f (Circle.core e σ))=none := by
  cases h:find (rename f (Circle.core e σ)) with
  | none=>rfl
  | some l=>
    have count := (find_exact _ l h).2.1
    change hits ((Circle.core e σ).map (WiringResidue.move f)) l.u=2 at count
    by_cases appears : ∃i,f i=l.u
    · obtain ⟨i,eq⟩:=appears
      rw [←eq,WiringResidue.lift_hits f inj,core_hits] at count
      contradiction
    · rw [WiringResidue.outside_hits f _ l.u (fun i h=>appears ⟨i,h⟩)] at count
      contradiction

theorem finished (e σ : Order n) (R : Wiring ℕ) (got : extract (SharingCircle.word e σ)=some R) :
    find R=none := by
  rw [extract_word,Option.some.injEq] at got
  subst R
  apply saturated
  intro a b h
  have same := finProdFinEquiv.injective (Fin.ext h : finProdFinEquiv (SharingCircle.data a)=finProdFinEquiv (SharingCircle.data b))
  exact congrArg Prod.fst same

end PhysicalPnp.WiringPrivatePair
