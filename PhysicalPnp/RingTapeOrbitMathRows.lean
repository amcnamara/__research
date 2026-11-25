import PhysicalPnp.RingTapeOrbitMathProof

/-! The three consecutive fields printed for every source row are precisely the
native lookup's ordinal-indexed name list. -/
namespace PhysicalPnp.RingTapeOrbitMath
open WiringTripleRouting SharingCircle

theorem flat_count (F : List (Triple V)) : (F.flatMap Triple.sites).length=F.length*3 := by
  induction F with
  | nil => rfl
  | cons t F ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul];
                      change 3+_= _;omega

private theorem flat_at (F : List (Triple V)) (i : Fin F.length) (j : Color) :
    (F.flatMap Triple.sites)[i.val*3+j.val]?=some (pick (F.get i) j) := by
  induction F with
  | nil => exact Fin.elim0 i
  | cons t F ih =>
    induction i using Fin.cases with
    | zero => fin_cases j <;> rfl
    | succ i =>
      change ((t.sites)++F.flatMap Triple.sites)[(i.val+1)*3+j.val]?=_
      rw [List.getElem?_append_right (by change 3≤(i.val+1)*3+j.val;omega)]
      simpa only [show ((i.val+1)*3+j.val)-t.sites.length=i.val*3+j.val by change _ - 3 = _;omega]
        using ih i

theorem key_order (F : List (Triple V)) :
    F.flatMap Triple.sites=(occurrences F.length).map (name F) := by
  apply List.ext_getElem
  · rw [flat_count,List.length_map,occurrence_count]
  · intro i hi hj
    let j : Fin (F.length*3):=⟨i,by rwa [flat_count] at hi⟩
    let o : Occ F.length:=finProdFinEquiv.symm j
    have number : o.1.val*3+o.2.val=i := by
      have e:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
      change o.2.val+3*o.1.val=i at e
      omega
    have get:=flat_at F o.1 o.2
    rw [number,List.getElem?_eq_getElem hi] at get
    rw [Option.some.inj get]
    simp only [occurrences,List.getElem_map,List.getElem_finRange]
    rfl

theorem nextKey_flat (F : List (Triple ℕ)) (s : Occ F.length) :
    nextKey (F.flatMap Triple.sites) (finProdFinEquiv s).val (name F s)=
      (finProdFinEquiv (next (name F) s)).val := by
  rw [key_order,nextKey_name]

end PhysicalPnp.RingTapeOrbitMath
