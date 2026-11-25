import PhysicalPnp.TernaryGridSingleton
import PhysicalPnp.WiringTernary
import PhysicalPnp.WiringResidueShape

/-! Each four-site lock has three proper exact-one rows, one Boolean
solution and a full affine line over F₃. Replication turns a compact
factorized answer into an exponential expanded table in every bijective
parameterization. -/
namespace PhysicalPnp.TernaryGridPolynomial.Locks

open WiringResidue (Wiring Bits formula emit move)
open SharingCircle (Triple)

def rows : Wiring (Fin 4) := [⟨1,2,3⟩,⟨0,2,3⟩,⟨0,1,3⟩]

def board (k : ℕ) : Wiring (Fin k×Fin 4) :=
  (List.finRange k).flatMap fun i => rows.map (move (Prod.mk i))

def cell (t : Scalar) (j : Fin 4) := if j=3 then t+1 else t

def phase (p : Point k) (v : Fin k×Fin 4) := cell (p v.1) v.2

private theorem field_rows (x : Fin 4→Scalar) :
    WiringTernary.Satisfies rows x ↔ x=cell (x 0) := by
  have finite : ∀ a : Fin 4→Scalar, a 1+a 2+a 3=1 ∧ a 0+a 2+a 3=1 ∧ a 0+a 1+a 3=1 ↔ a=cell (a 0) := by
    decide +kernel
  simpa [WiringTernary.Satisfies,rows] using finite x

theorem exact_chart (x : Fin k×Fin 4→Scalar) :
    WiringTernary.Satisfies (board k) x ↔ ∃! p : Point k, phase p=x := by
  have localRows : WiringTernary.Satisfies (board k) x ↔ ∀i, WiringTernary.Satisfies rows (fun j=>x (i,j)) := by
    simp only [WiringTernary.Satisfies,board,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
    constructor
    · intro ok i r mem
      exact ok _ ⟨i,r,mem,rfl⟩
    · rintro ok _ ⟨i,r,mem,rfl⟩
      exact ok i r mem
  rw [localRows]
  constructor
  · intro ok
    let p : Point k := fun i => x (i,0)
    have eq : phase p=x := by
      funext ⟨i,j⟩
      exact (congrFun ((field_rows _).mp (ok i)) j).symm
    refine ⟨p,eq,?_⟩
    intro q h
    funext i
    simpa [phase,cell,p] using congrFun h (i,0)
  · rintro ⟨p,h,_⟩
    subst x
    intro i
    apply (field_rows _).mpr
    change cell (p i)=cell (cell (p i) 0)
    rw [show cell (p i) 0=p i by simp [cell]]

def bits (v : Fin k×Fin 4) : Bool := decide (v.2=3)

theorem one_model (x : Bits (Fin k×Fin 4)) : (formula (board k)).eval x=true ↔ x=bits := by
  have localBool : ∀ u : Fin 4→Bool, (formula rows).eval u=true ↔ u=fun j=>decide (j=3) := by
    decide +kernel
  rw [WiringResidue.checks]
  simp only [board,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · intro ok
    funext ⟨i,j⟩
    have local_ : (formula rows).eval (fun j=>x (i,j))=true :=
      (WiringResidue.checks ..).mpr (fun r mem=>ok _ ⟨i,r,mem,rfl⟩)
    exact congrFun ((localBool _).mp local_) j
  · rintro rfl _ ⟨i,r,mem,rfl⟩
    exact (WiringResidue.checks ..).mp ((localBool (fun j=>bits (i,j))).mpr rfl) r mem

theorem raw_sat (k : ℕ) : HistoryCNF.BinarySAT (emit (board k)) := by
  rw [WiringResidue.emit_iff,Fintype.card_pos_iff]
  exact ⟨⟨bits,(one_model _).mpr rfl⟩⟩

theorem bits_polynomial (k : ℕ) : (emit (board k)).length ≤ 1+(8*k+3)*(39*k) := by
  have rowsCount : (board k).length=k*3 :=
    WiringResidue.all_length (fun i : Fin k=>rows.map (move (Prod.mk i))) 3 (by simp [rows])
  have bound := WiringResidue.bits_polynomial (board k)
  rw [rowsCount] at bound
  convert bound using 1
  ring

def score (p : Point k) := ∏ i, ∏ j : Fin 4, phase p (i,j)

theorem spike (p : Point k) :
    score p=if p=(fun _=>1) then (2:Scalar)^k else 0 := by
  have local_ : ∀t : Scalar, (∏ j : Fin 4,cell t j) = if t=1 then 2 else 0 := by decide +kernel
  simp only [score,phase,local_]
  by_cases h : p=fun _=>1
  · subst p; simp
  · have zero : ∃j,p j≠1 := by by_contra! all_; exact h (funext all_)
    obtain ⟨i,bad⟩:=zero
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bad])]

/-- Even an input-dependent choice of a bijective chart for this full
affine space cannot shrink a reduced table below 2^k entries. -/
theorem every_chart (k : ℕ) (chart : Point k ≃ Point k) (t : Table k)
    (rep : ∀x, value t x=score (chart x)) : 2^k≤t.length :=
  after_bijection score (fun _=>1) (2^k) (pow_ne_zero _ (by decide)) spike chart t rep

def factors (k : ℕ) : List (Factor k) := (List.finRange k).flatMap fun i =>
  (List.finRange 4).map fun j => ⟨if j=3 then 1 else 0,[(i,1)]⟩

theorem compiled (p : Point k) : value (contract (factors k)) p=score p := by
  rw [contract_value]
  have block (i : Fin k) : ((List.finRange 4).map (fun j : Fin 4 =>
      (Factor.eval ⟨if j=3 then 1 else 0,[(i,1)]⟩ p))).prod = ∏ j : Fin 4, cell (p i) j := by
    rw [←List.ofFn_eq_map,List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j=3 <;> simp [Factor.eval,cell,h,add_comm]
  simp only [factors,List.map_flatMap,List.map_map,Function.comp_def,score,phase]
  rw [List.flatMap_def,List.prod_flatten,List.map_map]
  change ((List.finRange k).map (fun i => ((List.finRange 4).map _).prod)).prod=_
  simp_rw [block]
  rw [←List.ofFn_eq_map,List.prod_ofFn]

theorem expanded_size (k : ℕ) : 2^k ≤ (contract (factors k)).length :=
  every_chart k (Equiv.refl _) _ compiled

end PhysicalPnp.TernaryGridPolynomial.Locks
