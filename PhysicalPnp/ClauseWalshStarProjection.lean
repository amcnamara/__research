import PhysicalPnp.ClauseWalshStarParameters
import PhysicalPnp.ParityWitnessProjection
import PhysicalPnp.ClauseParityBudget

/-! The same connected star has a one-error satisfying assignment and an
odd visible witness count. Preserving the full witness set under any affine
hidden-spin projection therefore requires exponentially many error labels. -/

namespace PhysicalPnp.ClauseWalshStar

open ParityCutRank (Space word)
open ParityWitnessProjection (Represents)
open ParsimoniousCNF (Models)

private def fromLeaves (b : ℕ) : Option (Fin b→Bool)→Models (formula b)
  | none => ⟨shortcut b,shortcut_model b⟩
  | some v => ⟨Fin.cons true v,(sat_iff b _).mpr (.inl (Fin.cons_zero ..))⟩

/-- Every hub-high assignment is free on the leaves, and exactly one
hub-low assignment satisfies all clauses. -/
def choices (b : ℕ) : Models (formula b) ≃ Option (Fin b→Bool) where
  toFun x := if x.val (hub b) then some (Fin.tail x.val) else none
  invFun := fromLeaves b
  left_inv x := by
    apply Subtype.ext
    cases hh : x.val (hub b) with
    | false =>
      change (fromLeaves b (if x.val (hub b) then some (Fin.tail x.val) else none)).val=x.val
      simp only [hh,Bool.false_eq_true,if_false,fromLeaves]
      have ok := ((sat_iff b _).mp x.property).resolve_left (by simp [hh])
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa [shortcut,hub] using hh.symm
      · simpa [shortcut,hub,Fin.succ_ne_zero] using (ok j).symm
    | true =>
      change (fromLeaves b (if x.val (hub b) then some (Fin.tail x.val) else none)).val=x.val
      simp only [hh,if_true,fromLeaves]
      change x.val 0=true at hh
      exact (congrArg (fun v=>Fin.cons v (Fin.tail x.val)) hh).symm.trans (Fin.cons_self_tail _)
  right_inv v := by
    cases v with
    | none => simp [fromLeaves,shortcut,hub]
    | some tail => simp [fromLeaves,hub,Fin.tail_cons]

theorem model_card (b : ℕ) : Fintype.card (Models (formula b))=2^b+1 := by
  rw [Fintype.card_congr (choices b),Fintype.card_option,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- Encode the actual raw CNF's satisfying assignments as binary vectors. -/
def models (b : ℕ) : Finset (Space (b+1)) :=
  (Finset.univ.filter (fun x : Fin (b+1)→Bool=>(formula b).eval x=true)).map (word (b+1)).toEmbedding

theorem models_raw (b : ℕ) (x : Fin (b+1)→Bool) : word (b+1) x∈models b ↔ (formula b).eval x=true := by
  simp [models]

theorem models_card (b : ℕ) : (models b).card=2^b+1 := by
  rw [models,Finset.card_map,←Fintype.card_subtype]
  exact model_card b

theorem error_labels (b : ℕ) (nonempty : 0<b)
    (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space (b+1))
    {want shift allowed} (rep : Represents A P want shift allowed (models b)) :
    2^b+1≤allowed.card := by
  have odd : (models b).card%2=1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonempty.ne'
    rw [models_card,pow_succ]
    omega
  exact (models_card b) ▸ ParityWitnessProjection.odd_lower A P rep odd

theorem solver_budget (b : ℕ) (nonempty : 0<b) : ClauseParityBudget.budget (formula b)=b :=
  zero_budget b nonempty

/-- Label each visible model by its own binary word. This realizes the exact
cardinality lower bound; it specifies the allowed set using the raw formula. -/
theorem identity_encoding (b : ℕ) :
    Represents (LinearMap.id : Space (b+1)→ₗ[ZMod 2] Space (b+1)) LinearMap.id 0 0 (models b) (models b) := by
  intro v
  simp

end PhysicalPnp.ClauseWalshStar
