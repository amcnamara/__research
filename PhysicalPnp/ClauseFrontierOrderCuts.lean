import PhysicalPnp.ClauseFrontierOrderParity

/-! After exactly half of the original source bits have been read, pair
the read sources bijectively with the unread sources. A word places the
same bit on both ends of each pair, hence its published XOR is zero
wherever the ordering happens to put that output. -/
namespace PhysicalPnp.ClauseFrontierOrder

def inspected (order : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i=>(order.symm i).val<t

@[simp] theorem mem_inspected (order : Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    i∈inspected order t ↔ (order.symm i).val<t := by simp [inspected]

namespace Parity
open IsingPatchNetwork (Increasing)

def inputs (U : Finset (Fin (width v))) := Finset.univ.filter (fun i : Fin v=>data i∈U)
@[simp] theorem mem_inputs (U : Finset (Fin (width v))) (i : Fin v) : i∈inputs U ↔ data i∈U := by simp [inputs]

private theorem rises (f : ℕ→ℕ) (start : f 0=0) (step : ∀i,f (i+1)≤f i+1) (d : ℕ)
    (reaches : m≤f d) : ∃ t≤d,f t=m := by
  induction d with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ d ih =>
    by_cases done_ : m≤f d
    · obtain ⟨t,h,e⟩ := ih done_; exact ⟨t,by omega,e⟩
    · have one := step d
      exact ⟨d+1,le_rfl,by omega⟩

theorem middle (m : ℕ) (ord : Equiv.Perm (Fin (width (2*m)))) :
    ∃ t≤width (2*m),(inputs (inspected ord t)).card=m := by
  let ys (t : ℕ) := inputs (inspected ord t)
  have entry (t : ℕ) (i : Fin (2*m)) : i∈ys t ↔ (ord.symm (data i)).val<t := by simp [ys]
  have inject : Function.Injective (fun i : Fin (2*m)=>(ord.symm (data i)).val) :=
    fun _ _ h=>(data_inj ..).mp (ord.symm.injective (Fin.ext h))
  apply rises (fun t=>(ys t).card)
  · simp [ys,inputs,inspected]
  · intro t
    by_cases ex : ∃ i : Fin (2*m),(ord.symm (data i)).val=t
    · obtain ⟨i,pos⟩ := ex
      have inc : ys (t+1)⊆insert i (ys t) := by
        intro j hj
        have bound := (entry _ j).mp hj
        by_cases eq : (ord.symm (data j)).val=t
        · exact Finset.mem_insert.mpr (.inl (inject (eq.trans pos.symm)))
        · exact Finset.mem_insert.mpr (.inr ((entry _ j).mpr (by omega)))
      exact (Finset.card_le_card inc).trans (Finset.card_insert_le ..)
    · have sub : ys (t+1)⊆ys t := by
        intro i hi
        have small : (ord.symm (data i)).val<t+1 := (entry (t+1) i).mp hi
        have ne : (ord.symm (data i)).val≠t := fun eq=>ex ⟨i,eq⟩
        exact (entry t i).mpr (lt_of_le_of_ne (Nat.le_of_lt_succ small) ne)
      exact (Finset.card_le_card sub).trans (Nat.le_succ _)
  · have full : ys (width (2*m))=Finset.univ := Finset.eq_univ_of_forall
      (fun i=>(entry _ i).mpr (ord.symm (data i)).isLt)
    rw [full,Finset.card_univ,Fintype.card_fin]
    omega

def pair (i j : Fin v) (ne : i≠j) : Edge v :=
  if h:i<j then ⟨(i,j),h⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) ne.symm⟩

theorem equation {z : Fin (width n)→Bool} (ok : (formula n).eval z=true) (i j : Fin n) (ne : i≠j) :
    z (parity (pair i j ne))=(z (data i) ^^ z (data j)) := by
  have h := (models n z).mp ok (pair i j ne)
  by_cases ord : i<j
  · simpa only [pair,dif_pos ord] using h
  · simpa only [pair,dif_neg ord,Bool.xor_comm (z (data j)) (z (data i))] using h

theorem pair_zero (d : Fin v→Bool) (i j : Fin v) (ne : i≠j) (eq : d i=d j) :
    extend d (parity (pair i j ne))=false := by
  rw [equation (extend_valid d),extend_data,extend_data,eq,Bool.xor_self]

abbrev Digits (m : ℕ) := Fin m→Bool

/-- In each column the diagonal prefix accepts. No prefix, including one
outside the diagonal, can accept two of the marked suffixes. -/
theorem private_suffixes (m : ℕ) (U : Finset (Fin (width (2*m)))) (half : (inputs U).card=m) :
    ∃ seed : Digits m→(Fin (width (2*m))→Bool),
      (∀u,decision (formula _) U (seed u) (seed u)=true) ∧
      ∀z u v,decision (formula _) U z (seed u)=true → decision (formula _) U z (seed v)=true → u=v := by
  let P := inputs U
  have leftCard : P.card=m := half
  have rightCard : Pᶜ.card=m := by rw [Finset.card_compl,Fintype.card_fin,leftCard]; omega
  let left := (P.orderIsoOfFin leftCard).toEquiv
  let right := (Pᶜ.orderIsoOfFin rightCard).toEquiv
  let both (u : Digits m) (i : Fin (2*m)) :=
    if h : i∈P then u (left.symm ⟨i,h⟩) else u (right.symm ⟨i,Finset.mem_compl.mpr h⟩)
  have lval (u : Digits m) (i : Fin m) : both u (left i)=u i := by simp [both,(left i).property]
  have rin (i : Fin m) : (right i).val∉P := Finset.mem_compl.mp (right i).property
  have rval (u : Digits m) (i : Fin m) : both u (right i)=u i := by simp [both,rin]
  refine ⟨fun u=>extend (both u),fun u=>by simpa only [decision,mix_same] using extend_valid (both u),?_⟩
  intro z u v hu hv
  funext i
  let a := (left i).val
  let b := (right i).val
  have ai : data a∈U := (mem_inputs ..).mp (left i).property
  have bo : data b∉U := fun h=>rin i ((mem_inputs ..).mpr h)
  have ne : a≠b := fun h=>bo (h ▸ ai)
  let e := pair a b ne
  have check (d : Digits m) (good : decision (formula _) U z (extend (both d))=true) :
      (if parity e∈U then z (parity e) else false)=(z (data a) ^^ d i) := by
    have test := equation good a b ne
    have zero := pair_zero (both d) a b ne ((lval d i).trans (rval d i).symm)
    change (if parity e∈U then z (parity e) else extend (both d) (parity e))=
      (mix U z (extend (both d)) (data a) ^^ mix U z (extend (both d)) (data b)) at test
    change extend (both d) (parity e)=false at zero
    have left_ : mix U z (extend (both d)) (data a)=z (data a) := if_pos ai
    have right_ : mix U z (extend (both d)) (data b)=d i := (if_neg bo).trans ((extend_data _ b).trans (rval d i))
    rwa [zero,left_,right_] at test
  have same := (check u hu).symm.trans (check v hv)
  cases val : z (data a) <;> simpa [val] using same

theorem both_frontiers (m : ℕ) (U : Finset (Fin (width (2*m)))) (half : (inputs U).card=m) :
    2^m≤(rowFrontier (formula _) U).card ∧ 2^m≤(residualFrontier (formula _) U).card := by
  obtain ⟨seed,yes,exclusive⟩ := private_suffixes m U half
  have raw := certified_count _ _ (rows_mono (formula _) U) seed seed yes exclusive
  have semantic := certified_count _ _ (residual_mono (formula _) U) seed seed yes exclusive
  simpa only [Digits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using And.intro raw semantic

theorem every_order (m : ℕ) (ord : Equiv.Perm (Fin (width (2*m)))) : ∃ t≤width (2*m),
    let U := inspected ord t
    (inputs U).card=m ∧ 2^m≤(rowFrontier (formula _) U).card ∧ 2^m≤(residualFrontier (formula _) U).card := by
  obtain ⟨t,le_,half⟩ := middle m ord
  exact ⟨t,le_,half,both_frontiers m _ half⟩

end Parity
end PhysicalPnp.ClauseFrontierOrder
