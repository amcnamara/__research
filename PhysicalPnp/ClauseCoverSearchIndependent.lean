import PhysicalPnp.ClauseCoverSearchMatching

/-! Inside a single seven-site forcer any two deletions leave a ternary row.
Independent source triples therefore cost three deletions per compiled gadget.
Their explicit model is available for every choice of literal signs. -/
namespace PhysicalPnp.ClauseCoverSearchFamily

open Std.Sat (CNF)
open ClauseOccurrenceCycle (Source original)
open ClauseLinearCover (mapSite mount formula)
open ClauseLinearForcer (Name row)
open ClauseCoverSearch (Covers)
open private length_relabel from PhysicalPnp.ClauseCoverSearchFamily

def independent (sign : Fin m→Fin 3→Bool) : Source (m*3) m := fun k j=>(tripleSite k j,sign k j)

private def blockNumber (m : ℕ) : (Fin m × Name) ≃ Fin (m*3+m*4) :=
  (Equiv.prodSumDistrib _ _ _).trans ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans (ClauseLinearCover.index _ _))

private theorem on_block (sign : Fin m→Fin 3→Bool) (k : Fin m) (v : Name) :
    blockNumber m (k,v)=mapSite (independent sign) k v := by cases v <;> rfl

private theorem single_forcer_minimum : ∀(sign : Fin 3→Bool) (s : Finset Name),
    (∀j,(List.filter (fun l=>decide (l.1∉s)) (row sign j)).length≤2) → 3≤s.card := by decide +kernel

/-- Each of the m copies needs three distinct deletions and their complete
sets of seven physical variable names are disjoint. -/
theorem independent_minimum (sign : Fin m→Fin 3→Bool) :
    (∃s,s.card=m*3 ∧ Covers s (formula (independent sign))) ∧
    ∀s,Covers s (formula (independent sign)) → m*3≤s.card := by
  refine ⟨⟨_,data_count _ _,linear_cover _⟩,?_⟩
  intro s cover
  let part (k : Fin m) := Finset.univ.filter (fun v : Name=>blockNumber m (k,v)∈s)
  have agree (k : Fin m) (v : Name) : mapSite (independent sign) k v∈s ↔ v∈part k := by
    rw [←on_block]
    simp [part]
  have three (k) : 3≤(part k).card := by
    apply single_forcer_minimum (sign k)
    intro j
    rw [←length_relabel (mapSite (independent sign) k) (part k) s (agree k)]
    exact cover (mount (independent sign) k j) (List.mem_flatMap.mpr ⟨k,by simp,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
  let place (z : Σ k,↥(part k)) : ↥s := ⟨blockNumber m (z.1,z.2.val),(Finset.mem_filter.mp z.2.property).2⟩
  have inj : Function.Injective place := by
    rintro ⟨i,a⟩ ⟨j,b⟩ equal
    have pairs : (i,(a : Name))=(j,(b : Name)) := (blockNumber m).injective (congrArg Subtype.val equal)
    obtain rfl := congrArg Prod.fst pairs
    have same : a=b := Subtype.ext (congrArg Prod.snd pairs)
    cases same
    rfl
  have count := Fintype.card_le_of_injective place inj
  simp only [Fintype.card_sigma,Fintype.card_coe] at count
  calc
    m*3=∑_ : Fin m,(3:ℕ) := by simp
    _≤∑k : Fin m,(part k).card := Finset.sum_le_sum (fun k _=>three k)
    _≤_ := count

def choice (sign : Fin m→Fin 3→Bool) (v : Fin (m*3)) : Bool :=
  let ij : Fin m × Fin 3 := finProdFinEquiv.symm v
  sign ij.1 ij.2

/-- Each data spin takes the sign of its own occurrence. The verified forcer
extension then supplies the private switches on the compiled formula. -/
theorem independent_model (sign : Fin m→Fin 3→Bool) :
    (formula (independent sign)).eval (ClauseLinearCover.lift (independent sign) (choice sign))=true := by
  apply (ClauseLinearCover.lift_accepts ..).mpr
  simp only [original,CNF.eval,List.all_eq_true,List.mem_ofFn,forall_exists_index]
  intro c k eq
  subst c
  apply List.any_eq_true.mpr
  exact ⟨_,List.mem_ofFn.mpr ⟨0,rfl⟩,by simp [independent,choice,tripleSite]⟩

end PhysicalPnp.ClauseCoverSearchFamily
