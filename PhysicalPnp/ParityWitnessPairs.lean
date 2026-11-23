import PhysicalPnp.ParityWitnessProjection
import PhysicalPnp.ParityMinimumBudgetSupports
import PhysicalPnp.LocalReferenceSpin

/-! Each positive OR on its own two spins has three witnesses. Even arbitrary
hidden spins and affine readout cannot represent all of these witnesses by a
small set of admissible parity errors. -/

namespace PhysicalPnp.ParityWitnessPairs

open ParityCutRank (Space word bit)
open ParityWitnessProjection (Represents)
open ParityMinimumBudget (candidates active mask)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)

def formula (b : ℕ) : Formula (b+b) :=
  List.ofFn (fun i : Fin b=>[(Fin.castAdd b i,true),(Fin.natAdd b i,true)])

def models (b : ℕ) : Finset (Space (b+b)) :=
  Finset.univ.filter (fun v=>∀ i : Fin b, v (Fin.castAdd b i)≠0 ∨ v (Fin.natAdd b i)≠0)

theorem represents_raw (x : Fin (b+b)→Bool) : word (b+b) x∈models b ↔ (formula b).eval x=true := by
  have test (u : Bool) : bit u≠0 ↔ u=true := by cases u <;> decide
  simp [models,formula,CNF.eval,CNF.Clause.eval,word,Equiv.piCongrRight,test,exists_or]

private abbrev Options := {p : ZMod 2 × ZMod 2 // p.1≠0 ∨ p.2≠0}

private def choices (b : ℕ) : ↥(models b) ≃ (Fin b→Options) where
  toFun v i := ⟨(v.val (Fin.castAdd b i),v.val (Fin.natAdd b i)),(Finset.mem_filter.mp v.property).2 i⟩
  invFun q := ⟨Fin.append (fun i=>(q i).val.1) (fun i=>(q i).val.2),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>by simpa only [Fin.append_left,Fin.append_right] using (q i).property⟩⟩
  left_inv v := Subtype.ext Fin.append_castAdd_natAdd
  right_inv q := by funext i; apply Subtype.ext; simp only [Fin.append_left,Fin.append_right,Prod.mk.eta]

theorem count (b : ℕ) : (models b).card=3^b := by
  rw [←Fintype.card_coe,Fintype.card_congr (choices b),Fintype.card_fun,Fintype.card_fin]
  rw [show Fintype.card Options=3 by decide]

theorem error_labels (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed} (rep : Represents A P want shift allowed (models b)) : 3^b≤allowed.card := by
  have odd : (models b).card%2=1 := by rw [count,Nat.pow_mod]; simp
  simpa only [count] using ParityWitnessProjection.odd_lower A P rep odd

/-- Every error that can pass a positive integer budget is represented among
the ordered sparse candidates, including errors with weight greater than one. -/
theorem affordable_patterns {allowed : Finset (Space t)} (w : Fin t→ℕ) (positive : ∀ i,0<w i)
    (budget : ℕ) (limit : ∀ e∈allowed,ParityMinimum.cost w ((word t).symm e)≤budget) :
    allowed.card≤(candidates t budget).length := by
  let codes := (candidates t budget).map (fun s=>word t (mask s))
  have sub : allowed⊆codes.toFinset := by
    intro e mem
    let x := (word t).symm e
    have size := (ParityMinimumBudget.active_length w positive x).trans (limit _ mem)
    have h : active x ∈ candidates t budget := (ParityMinimumBudget.mem_candidates _).2
      ⟨List.filter_sublist,size⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨active x,h,by simp [x]⟩)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le codes |>.trans_eq (List.length_map ..))

theorem budget_lower (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+b))
    {want shift allowed} (rep : Represents A P want shift allowed (models b))
    (w : Fin t→ℕ) (positive : ∀ i,0<w i) (budget : ℕ)
    (limit : ∀ e∈allowed,ParityMinimum.cost w ((word t).symm e)≤budget) :
    3^b≤∑ j : Fin (min t budget+1),t.choose j.val := by
  rw [←ParityMinimumBudget.candidate_count]
  exact (error_labels A P rep).trans (affordable_patterns w positive budget limit)

end PhysicalPnp.ParityWitnessPairs
